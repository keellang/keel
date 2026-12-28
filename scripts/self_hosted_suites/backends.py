from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import json
import os
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse

from . import ctx
from .ctx import (
    _ABSDIFF_OK_SRC,
    _ABSDIFF_SPAN_BASE,
    _ABSDIFF_SPAN_CASES,
    _ABSDIFF_WANT_OK,
    ALLOWED_PRIVATE_KEEL_RT,
    COMPILER_LAYER_ALLOWLIST,
    EXE_EXT,
    FROZEN_KEEL_RT_H_BLAKE256,
    GC_CORE_SYMBOLS,
    IS_WIN,
    LINK_LIBS,
    OBJ_EXT,
    REPO,
    RETIRED_V02_TOKENS,
    THREAD_LIBS,
    file_uri,
    make_env,
    parallel_call,
    run_cmd,
    run_with_permits,
    toml_escape_path,
    write_file,
)

def _find_d8():
    hit = shutil.which("d8") or shutil.which("d8.bat")
    if hit:
        return hit
    roots = [
        os.environ.get("ANDROID_HOME", ""),
        os.environ.get("ANDROID_SDK_ROOT", ""),
        os.path.join(os.environ.get("LOCALAPPDATA", ""), "Android", "Sdk") if IS_WIN else "",
    ]
    exe = "d8.bat" if IS_WIN else "d8"
    for root in roots:
        if not root:
            continue
        bt = os.path.join(root, "build-tools")
        if os.path.isdir(bt):
            for ver in sorted(os.listdir(bt), reverse=True):
                cand = os.path.join(bt, ver, exe)
                if os.path.isfile(cand):
                    return cand
    return None


def _find_android_jar(api_level="34"):
    roots = [
        os.environ.get("ANDROID_HOME", ""),
        os.environ.get("ANDROID_SDK_ROOT", ""),
        os.path.join(os.environ.get("LOCALAPPDATA", ""), "Android", "Sdk") if IS_WIN else "",
    ]
    for root in roots:
        if not root:
            continue
        cand = os.path.join(root, "platforms", f"android-{api_level}", "android.jar")
        if os.path.isfile(cand):
            return cand
    return None


def _check_java_major(java_bin, javac_bin):
    ver = run_cmd([javac_bin, "-version"], check=False)
    text = (ver.stdout + ver.stderr).decode("utf-8", "replace")
    m = re.search(r"javac\s+(\d+)", text)
    return int(m.group(1)) if m else 0


def suite_jvm_backend(keel):
    checks = 0
    javac = shutil.which("javac")
    java = shutil.which("java")
    if not java or not javac:
        # Clean CI machines without a JDK still run lint & unit checks; fail only if explicitly required.
        if os.environ.get("KEEL_REQUIRE_JVM") == "1":
            raise AssertionError("javac and java required when KEEL_REQUIRE_JVM=1")
        print("[SKIP] jvm_backend: java/javac not installed", flush=True)
        return 0
    if _check_java_major(java, javac) < 21:
        for cand_bin in [
            os.path.join(os.environ.get("USERPROFILE", ""), "scoop", "apps", "temurin25-jdk", "current", "bin") if IS_WIN else "",
            os.path.join(os.environ.get("USERPROFILE", ""), "scoop", "apps", "temurin21-jdk", "current", "bin") if IS_WIN else "",
        ]:
            if cand_bin and os.path.isfile(os.path.join(cand_bin, "javac.exe" if IS_WIN else "javac")):
                javac = os.path.join(cand_bin, "javac.exe" if IS_WIN else "javac")
                java = os.path.join(cand_bin, "java.exe" if IS_WIN else "java")
                break
    assert _check_java_major(java, javac) >= 21, f"JDK >= 21 required for JVM backend (found {javac})"
    rt_dir = os.path.join(REPO, "runtime", "jvm")
    java_srcs = sorted(os.path.join(rt_dir, f) for f in os.listdir(rt_dir) if f.endswith(".java"))
    assert len(java_srcs) >= 2 and os.path.isfile(os.path.join(rt_dir, "KeelRt.java")), "missing runtime/jvm Java sources"
    with tempfile.TemporaryDirectory(prefix="keel_jvm_suite_") as tmp:
        corpus = json.loads(open(os.path.join(REPO, "tests/differential/corpus.json"), "r", encoding="utf-8").read())
        d8 = _find_d8()
        android_jar = _find_android_jar("34")
        if not d8 and os.environ.get("KEEL_REQUIRE_D8") == "1":
            raise AssertionError("d8 required when KEEL_REQUIRE_D8=1")

        # 1. Verify runtime/jvm/*.java compiles cleanly targeting JDK 21 (classfile v65, no hard-linked Thread.ofVirtual)
        def _check_javac():
            rt_out = os.path.join(tmp, "rt_out")
            os.makedirs(rt_out, exist_ok=True)
            run_cmd([javac, "--release", "21", "-g:none", "-Xlint:all", "-Xlint:-options", "-d", rt_out, *java_srcs])
            rt_classes = sorted(os.path.join(rt_out, f) for f in os.listdir(rt_out) if f.endswith(".class"))
            assert os.path.isfile(os.path.join(rt_out, "KeelRt.class")), "javac produced no KeelRt.class"
            local_checks = 0
            for cf in rt_classes:
                raw = open(cf, "rb").read()
                assert raw[:4] == b"\xca\xfe\xba\xbe", f"invalid classfile magic in {cf}"
                major = int.from_bytes(raw[6:8], "big")
                assert major == 65, f"expected JDK 21 classfile major 65 in {cf}, got {major}"
                assert b"ofVirtual" not in raw or b"MethodHandles" in raw, f"hard-linked Thread.ofVirtual() in {cf}"
                local_checks += 1
            return 1 + local_checks

        # 2. Full 32-case differential corpus parity + Android 14 (API 34) ART D8 compatibility per isolated case dir
        def _run_pos(case):
            name = case["name"]
            cdir = os.path.join(tmp, f"pos_{name}")
            src_path = os.path.join(cdir, f"{name}.keel")
            jar_path = os.path.join(cdir, f"{name}.jar")
            write_file(src_path, case["source"])
            run_cmd([keel, "--emit-jvm", jar_path, "--file", src_path])
            local_checks = 0

            def _run_jar():
                jr = run_cmd([java, "-Xverify:all", "-jar", jar_path])
                got = jr.stdout.decode("utf-8").replace("\r\n", "\n")
                want = case["stdout"].replace("\r\n", "\n")
                assert got == want, f"JVM corpus mismatch on {name}:\n--- want ---\n{want!r}\n--- got ---\n{got!r}"
                return 1

            sub_tasks = [_run_jar]
            if name == "e2e_v03":
                def _run_direct():
                    rj = run_cmd([keel, "--run-jvm", "--file", src_path])
                    assert rj.stdout.decode("utf-8").replace("\r\n", "\n") == "value: 44\ntrace: [\"sent\", \"cleanup\", \"invalid packet\", \"done\"]\n"
                    return 1
                sub_tasks.append(_run_direct)
            if d8 and name in ("e2e_v03", "dogfood_v03"):
                def _run_d8():
                    dex_dir = os.path.join(cdir, "dex")
                    os.makedirs(dex_dir, exist_ok=True)
                    d8_cmd = [d8]
                    if android_jar:
                        d8_cmd += ["--lib", android_jar]
                    d8_cmd += ["--min-api", "34", "--output", dex_dir, jar_path]
                    run_cmd(d8_cmd)
                    assert os.path.isfile(os.path.join(dex_dir, "classes.dex")), f"d8 produced no classes.dex for {name}"
                    return 1
                sub_tasks.append(_run_d8)
            local_checks += sum(parallel_call(sub_tasks))
            return local_checks

        def _run_neg(case):
            cdir = os.path.join(tmp, f"neg_{case['name']}")
            src_path = os.path.join(cdir, f"neg_{case['name']}.keel")
            write_file(src_path, case["source"])
            nr = run_cmd([keel, "--run-jvm", "--file", src_path], check=False)
            nerr = nr.stderr.decode("utf-8", "replace")
            assert nr.returncode == case["exit"] and nerr.startswith(case["code"] + ":"), (
                f"JVM negative diagnostic mismatch on {case['name']}: rc={nr.returncode}, stderr={nerr!r}"
            )
            return 1

        def _run_cli_and_conflict():
            cli_dir = os.path.join(tmp, "jvm_cli_app")
            write_file(os.path.join(cli_dir, "keel.toml"), '[package]\nname = "jvm_cli_app"\nversion = "0.1.0"\n')
            write_file(os.path.join(cli_dir, "src/main.keel"), 'pub fn main(args: List[String]) -> Int / IO { ignore(io.println(args.join(","))); 256 }\n')
            cli_jar = os.path.join(tmp, "jvm_cli_app.jar")
            run_cmd([keel, "--emit-jvm", cli_jar, "--project", cli_dir])
            cr = run_cmd([java, "-jar", cli_jar, "alpha", "beta"], check=False)
            assert cr.returncode == 1 and cr.stdout.decode("utf-8").replace("\r\n", "\n") == "alpha,beta\n", (
                f"JVM CLI mode mismatch: rc={cr.returncode}, out={cr.stdout!r}, err={cr.stderr!r}"
            )
            conflict_src = os.path.join(tmp, "jvm_conflict.keel")
            write_file(conflict_src, "fn main() -> Int = 1\n")
            bad_flag = run_cmd([keel, "--emit-jvm", cli_jar, "--run-jvm", "--file", conflict_src], check=False)
            assert bad_flag.returncode != 0, "expected --emit-jvm + --run-jvm conflict to fail"
            return 2

        def _run_absdiff_diamond_jvm():
            adir = os.path.join(tmp, "absdiff_diamond_jvm")
            os.makedirs(adir, exist_ok=True)
            ok_src = os.path.join(adir, "ok.keel")
            ok_jar = os.path.join(adir, "ok.jar")
            write_file(ok_src, _ABSDIFF_OK_SRC)
            run_cmd([keel, "--opt", "--emit-jvm", ok_jar, "--file", ok_src])
            jr = run_cmd([java, "-Xverify:all", "-jar", ok_jar])
            got = jr.stdout.decode("utf-8").replace("\r\n", "\n").strip()
            assert got == _ABSDIFF_WANT_OK, f"JVM CheckedAbsDiffDiamond mismatch:\nwant={_ABSDIFF_WANT_OK!r}\ngot={got!r}"
            for cname, call_expr, _ in _ABSDIFF_SPAN_CASES:
                sp = os.path.join(adir, f"{cname}.keel")
                jp = os.path.join(adir, f"{cname}.jar")
                write_file(sp, f"{_ABSDIFF_SPAN_BASE}fn main() -> Int / Mut {{ {call_expr} }}\n")
                run_cmd([keel, "--opt", "--emit-jvm", jp, "--file", sp])
                tr = run_cmd([java, "-Xverify:all", "-jar", jp], check=False)
                msg = (tr.stderr + tr.stdout).decode("utf-8", "replace")
                assert tr.returncode != 0 and "integer overflow" in msg, (
                    f"JVM CheckedAbsDiffDiamond trap mismatch on {cname}: rc={tr.returncode} msg={msg!r}"
                )
            return 5

        tasks = [
            _check_javac,
            *[lambda c=c: _run_pos(c) for c in corpus["canonical_eval"]],
            *[lambda c=c: _run_neg(c) for c in corpus["negative_diagnostics"]],
            _run_cli_and_conflict,
            _run_absdiff_diamond_jvm,
        ]
        checks += sum(parallel_call(tasks))
    return checks


def _is_legacy_framework_csc(path_str):
    norm = (path_str or "").replace("\\", "/").lower()
    return "microsoft.net/framework" in norm and norm.endswith("/csc.exe")


def _parse_dotnet_sdk_ver(ver):
    core = (ver or "").strip().split("-", 1)[0].split("+", 1)[0]
    parts = core.split(".")
    if len(parts) not in (2, 3) or not all(p.isdigit() for p in parts):
        return None
    major = int(parts[0])
    minor = int(parts[1])
    patch = int(parts[2]) if len(parts) == 3 else 0
    is_stable = 0 if "-" in (ver or "") else 1
    return (is_stable, major, minor, patch)


def _find_roslyn_csc_for_dotnet(dotnet_bin, match_csc=None):
    try:
        res = subprocess.run(
            [dotnet_bin, "--list-sdks"],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=15, check=False,
        )
    except OSError:
        return None, None
    if res.returncode != 0:
        return None, None
    match_norm = os.path.normcase(os.path.abspath(match_csc)) if match_csc else None
    best_key = None
    best_csc = None
    for line in res.stdout.decode("utf-8", "replace").splitlines():
        line = line.strip()
        if " [" not in line or not line.endswith("]"):
            continue
        ver, rest = line.split(" [", 1)
        sdk_dir = rest[:-1]
        ver = ver.strip()
        key = _parse_dotnet_sdk_ver(ver)
        if not key:
            continue
        cand = os.path.join(sdk_dir, ver, "Roslyn", "bincore", "csc.dll")
        if not os.path.isfile(cand):
            continue
        if match_norm and os.path.normcase(os.path.abspath(cand)) == match_norm:
            return cand, key
        if not match_norm and (best_key is None or key > best_key):
            best_key = key
            best_csc = cand
    return best_csc, best_key


def _find_clr_toolchain():
    is_win = os.name == "nt"
    exe_ext = ".exe" if is_win else ""
    home_dir = os.environ.get("USERPROFILE" if is_win else "HOME", "").strip()

    def find_first(cands):
        for p in cands:
            if p and os.path.isfile(p):
                return p
        return None

    env_dotnet = os.environ.get("KEEL_DOTNET", "").strip()
    dotnet_raw = [env_dotnet]
    dotnet_root = os.environ.get("DOTNET_ROOT", "").strip()
    if dotnet_root:
        dotnet_raw.append(os.path.join(dotnet_root, "dotnet" + exe_ext))
    dotnet_raw.append(shutil.which("dotnet"))
    if home_dir:
        dotnet_raw.append(os.path.join(home_dir, ".dotnet", "dotnet" + exe_ext))
    if not is_win:
        dotnet_raw.extend([
            "/usr/local/share/dotnet/dotnet",
            "/usr/share/dotnet/dotnet",
            "/opt/homebrew/opt/dotnet/libexec/dotnet",
            "/opt/homebrew/bin/dotnet",
        ])
    dotnet_cands = []
    seen = set()
    for cand in dotnet_raw:
        if cand and os.path.isfile(cand):
            norm = os.path.normcase(os.path.abspath(cand))
            if norm not in seen:
                seen.add(norm)
                dotnet_cands.append(cand)

    explicit_dotnet = env_dotnet if env_dotnet and os.path.isfile(env_dotnet) else None
    search_dotnets = [explicit_dotnet] if explicit_dotnet else dotnet_cands
    best_dotnet = explicit_dotnet or (dotnet_cands[0] if dotnet_cands else None)
    best_csc = None
    best_key = None
    env_csc = os.environ.get("KEEL_CSC", "").strip()
    if env_csc and os.path.isfile(env_csc) and not _is_legacy_framework_csc(env_csc):
        best_csc = env_csc
        if env_csc.lower().endswith(".dll"):
            for cand_dotnet in search_dotnets:
                owner_csc, _ = _find_roslyn_csc_for_dotnet(cand_dotnet, match_csc=env_csc)
                if owner_csc:
                    best_dotnet = cand_dotnet
                    break
    if best_csc is None:
        for cand_dotnet in search_dotnets:
            roslyn_csc, key = _find_roslyn_csc_for_dotnet(cand_dotnet)
            if roslyn_csc and (best_key is None or key > best_key):
                best_dotnet = cand_dotnet
                best_csc = roslyn_csc
                best_key = key
    if best_csc is None:
        which_csc = shutil.which("csc")
        if which_csc and not _is_legacy_framework_csc(which_csc):
            best_csc = which_csc

    ilasm_cands = [os.environ.get("KEEL_ILASM", "").strip(), shutil.which("ilasm")]
    if home_dir:
        ilasm_cands.append(os.path.join(home_dir, ".dotnet", "tools", "ilasm" + exe_ext))
    if is_win:
        win_dir = os.environ.get("WINDIR") or os.environ.get("SystemRoot") or ""
        if win_dir:
            fw = os.path.join(win_dir, "Microsoft.NET", "Framework64", "v4.0.30319")
            ilasm_cands.append(os.path.join(fw, "ilasm.exe"))
    ilasm = find_first(ilasm_cands)
    return best_dotnet, ilasm, best_csc


def suite_clr_backend(keel):
    checks = 0
    corpus_json = os.path.join(REPO, "tests/differential/corpus.json")
    data = json.loads(open(corpus_json, "r", encoding="utf-8").read())
    positives = data["canonical_eval"]
    negatives = data["negative_diagnostics"]
    kmi_golden = data["kmi_golden"]
    assert len(positives) == 12 and len(negatives) == 17, "unexpected corpus shape"
    dotnet, ilasm, csc = _find_clr_toolchain()
    clr_ready = bool(dotnet and ilasm and csc)
    req_clr = os.environ.get("KEEL_REQUIRE_CLR", "").strip() == "1"
    if req_clr and not clr_ready:
        raise AssertionError(
            f"KEEL_REQUIRE_CLR=1 but CLR toolchain incomplete: dotnet={dotnet} ilasm={ilasm} csc={csc}"
        )
    clr_env = make_env({"KEEL_CLR_RUNTIME_DIR": os.path.join(REPO, "runtime", "clr")})
    if dotnet:
        clr_env["KEEL_DOTNET"] = dotnet
    if ilasm:
        clr_env["KEEL_ILASM"] = ilasm
    if csc:
        clr_env["KEEL_CSC"] = csc

    with tempfile.TemporaryDirectory(prefix="keel_sh_clr_") as tmp:
        # Verify kmi_golden remains intact (all 32 corpus entries accounted for).
        golden_bytes = bytes.fromhex(kmi_golden["hex"])
        assert len(golden_bytes) == 827 and hashlib.blake2b(golden_bytes, digest_size=32).hexdigest() == kmi_golden["blake2b_256"]
        checks += 1

        # Each CLR case keeps one read-only src_path (so emitted source-span paths are deterministic)
        # while giving each invocation its own output/cwd directory so Windows DLL/PDB/ilasm never collide.
        def _run_clr_pos(case):
            name = case["name"]
            cdir = os.path.join(tmp, f"pos_{name}")
            src_path = os.path.join(cdir, f"{name}.keel")
            dir_a = os.path.join(cdir, "emit_a")
            dir_b = os.path.join(cdir, "emit_b")
            dir_r = os.path.join(cdir, "run_clr")
            for d in (dir_a, dir_b, dir_r):
                os.makedirs(d, exist_ok=True)
            il_a = os.path.join(dir_a, f"{name}.il")
            il_b = os.path.join(dir_b, f"{name}.il")
            write_file(src_path, case["source"])
            sub = [
                lambda: run_cmd([keel, "--emit-clr", il_a, "--file", src_path], cwd=dir_a, env=clr_env),
                lambda: run_cmd([keel, "--emit-clr", il_b, "--file", src_path], cwd=dir_b, env=clr_env),
            ]
            if clr_ready:
                sub.append(lambda: run_cmd([keel, "--run-clr", "--file", src_path], cwd=dir_r, env=clr_env))
            res_list = parallel_call(sub)
            text_a = open(il_a, "r", encoding="utf-8").read()
            text_b = open(il_b, "r", encoding="utf-8").read()
            assert text_a == text_b and ".assembly extern KeelClrRt" in text_a and ".entrypoint" in text_a, (
                f"CLR IL emit invalid or non-deterministic for {name}"
            )
            local_checks = 1
            if clr_ready:
                got = res_list[2].stdout.decode("utf-8").replace("\r\n", "\n")
                want = case["stdout"].replace("\r\n", "\n")
                assert got == want, f"CLR vs corpus mismatch on {name}:\nwant:\n{want}\ngot:\n{got}"
                local_checks += 1
            return local_checks

        def _run_clr_neg(case):
            name = case["name"]
            cdir = os.path.join(tmp, f"neg_{name}")
            src_path = os.path.join(cdir, f"neg_{name}.keel")
            il_path = os.path.join(cdir, f"neg_{name}.il")
            write_file(src_path, case["source"])
            res = run_cmd([keel, "--emit-clr", il_path, "--file", src_path], env=clr_env, check=False)
            err = res.stderr.decode("utf-8", "replace")
            assert res.returncode != 0 and case["code"] in err and not os.path.exists(il_path), (
                f"CLR failed to reject negative case {name} ({case['code']}): rc={res.returncode}, err={err!r}"
            )
            return 1

        tasks = [
            *[lambda c=c: _run_clr_pos(c) for c in positives],
            *[lambda c=c: _run_clr_neg(c) for c in negatives],
        ]

        if clr_ready:
            def _run_clr_dll():
                dll_src = os.path.join(tmp, "emit_dll.keel")
                dll_out = os.path.join(tmp, "emit_dll_dir", "prog.dll")
                write_file(dll_src, "fn main() -> Int = 42\n")
                run_cmd([keel, "--emit-clr", dll_out, "--file", dll_src], env=clr_env)
                for req_f in ("prog.dll", "prog.il", "prog.runtimeconfig.json", "KeelClrRt.dll"):
                    assert os.path.isfile(os.path.join(os.path.dirname(dll_out), req_f)), f"missing {req_f}"
                dres = run_cmd([dotnet, dll_out], env=clr_env)
                assert dres.stdout.decode("utf-8").replace("\r\n", "\n") == "value: 42\ntrace: []\n"
                return 2

            def _run_clr_cli(cname, code_src, want_rc, want_err):
                pdir = os.path.join(tmp, cname)
                os.makedirs(pdir, exist_ok=True)
                write_file(os.path.join(pdir, "keel.toml"), f'[package]\nname = "{cname}"\nversion = "0.1.0"\n')
                write_file(os.path.join(pdir, "src", "main.keel"), code_src)
                run_args = [keel, "--run-clr", "--project", pdir]
                if cname == "cli_zero":
                    run_args += ["--", "a", "b"]
                cres = run_cmd(run_args, env=clr_env, check=False)
                cerr = cres.stderr.decode("utf-8", "replace")
                assert cres.returncode == want_rc and (not want_err or want_err in cerr), (
                    f"CLR CLI {cname}: rc={cres.returncode} (want {want_rc}), err={cerr!r}"
                )
                return 1

            def _run_clr_w5_soundness():
                w5_src = os.path.join(tmp, "w5_soundness.keel")
                write_file(w5_src, """record FakeLen(len: Int)

fn c1_user_len() -> Int / Mut {
  let a = MutList[Int].new()
  a.push(10)
  a.push(20)
  let r = FakeLen(-1)
  let idx = r.len
  if idx < a.len { a[idx] } else { 0 }
}

fn c2_nine_cells() -> Int / Mut {
  let a = MutList[Int].new()
  a.push(10)
  a.push(20)
  let mut c0 = 0
  let mut c1 = 0
  let mut c2 = 0
  let mut c3 = 0
  let mut c4 = 0
  let mut c5 = 0
  let mut c6 = 0
  let mut c7 = 0
  let mut c8 = 0
  let mut step = 0
  while step < 10 {
    c8 = c7
    c7 = c6
    c6 = c5
    c5 = c4
    c4 = c3
    c3 = c2
    c2 = c1
    c1 = c0
    c0 = -1
    step = step + 1
  }
  if c8 < a.len { a[c8] } else { 0 }
}

fn alias_pop_helper(x: MutList[Int], y: MutList[Int]) -> Int / Mut {
  let v0 = x[0]
  let _ = y.pop()
  v0 + x[0]
}

fn c3_param_alias() -> Int / Mut {
  let a = MutList[Int].new()
  a.push(42)
  alias_pop_helper(a, a)
}

fn c4_transitive_ne(x: Int, n: Int) -> Int / Mut {
  let a = MutList[Int].new()
  let mut i = 0
  while i < n { a.push(i); i = i + 1 }
  let mut idx = 100
  if idx < x {
    if x != n {
      return a[idx]
    }
  }
  0
}

fn c5_short_circuit_join(flag: Bool) -> Int / Mut {
  let a = MutList[Int].new()
  a.push(7)
  let mut i = 0
  let ok = flag && i < a.len
  i = 100
  if ok { a[i] } else { 0 }
}

fn c6_pop_hdr_write(n: Int) -> Int / Mut {
  let a = MutList[Int].new()
  let mut i = 0
  while { let ok = i < n; i = 100; ok } {
    a.push(1)
    i = i + 1
  }
  let mut k = 0
  if k < n {
    k = n - 1
    if k < n { return a[k] }
  }
  0
}

fn c7_sq_stale_write(n: Int) -> Int / {} {
  let mut i = 2
  let q = i * i
  i = 9223372036854775807
  if q <= n { i + 1 } else { 0 }
}

fn c8_entry_sw_overflow(x: Int, k: Int) -> Int / {} {
  let v = match x {
    0 => if k < 10 { 1 } else { return 0 },
    1 => 2,
    2 => 3,
    3 => 4,
    _ => 5
  }
  k + 1 + v
}

fn c9_stale_cmp_cellget() -> Int / {} {
  let mut i = 0
  let ok = i < 10
  i = 9223372036854775807
  let saved = i
  if ok { i + 1 } else { saved }
}

fn c10_and_join_pop(flag: Bool) -> Int / Mut {
  let a = MutList[Int].new()
  a.push(99)
  let ok = flag && 0 < a.len
  let _ = a.pop()
  if ok { a[0] } else { 0 }
}

fn main() -> String / Mut {
  let r1 = match recover { c1_user_len() } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r2 = match recover { c2_nine_cells() } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r3 = match recover { c3_param_alias() } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r4 = match recover { c4_transitive_ne(101, 1) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r5 = match recover { c5_short_circuit_join(true) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r6 = match recover { c6_pop_hdr_write(10) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r7 = match recover { c7_sq_stale_write(100) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r8 = match recover { c8_entry_sw_overflow(2, 9223372036854775807) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r9 = match recover { c9_stale_cmp_cellget() } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let r10 = match recover { c10_and_join_pop(true) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10].join("|")
}
""")
                want = (
                    'value: "index out of bounds|index out of bounds|index out of bounds|'
                    'index out of bounds|index out of bounds|index out of bounds|'
                    'integer overflow|integer overflow|integer overflow|index out of bounds"\ntrace: []\n'
                )
                clr_r = run_cmd([keel, "--run-clr", "--file", w5_src], env=clr_env)
                clr_out = clr_r.stdout.decode("utf-8").replace("\r\n", "\n")
                nat_r = run_cmd([keel, "--run-native", "--file", w5_src], env=clr_env)
                nat_out = nat_r.stdout.decode("utf-8").replace("\r\n", "\n")
                assert clr_out == want and nat_out == want, (
                    f"W5 soundness regression failed:\n  clr={clr_out!r}\n  nat={nat_out!r}\n  want={want!r}"
                )
                return 10

            def _run_clr_w65b_soundness():
                w65b_src = os.path.join(tmp, "w65b_soundness.keel")
                write_file(w65b_src, """fn fmt_entries(es: List[(Int, Int)]) -> String / {} {
  let parts = List[String].build { out =>
    let mut i = 0
    while i < es.len {
      let (k, v) = es[i]
      out.push("${k}:${v}")
      i = i + 1
    }
  }
  parts.join(",")
}

fn s1_table_order_cow() -> String / Mut {
  let m = MutMap[Int, Int].new()
  let p0 = match m.insert(10, 100) { .Some(v) => v, .None => -1 }
  ignore(m.insert(20, 200))
  ignore(m.insert(30, 300))
  ignore(m.insert(40, 400))
  let p1 = match m.insert(20, 250) { .Some(v) => v, .None => -1 }
  let r0 = match m.remove(30) { .Some(v) => v, .None => -1 }
  ignore(m.insert(50, 500))
  ignore(m.insert(30, 350))
  let snap1 = m.snapshot()
  ignore(m.remove(10))
  ignore(m.insert(20, 999))
  ignore(m.insert(60, 600))
  let bm = Map[Int, Int].build { b =>
    ignore(b.insert(1, 11))
    ignore(b.insert(2, 22))
    let prev = b.insert(1, 111)
    match prev { .Some(x) => ignore(b.insert(3, x)), .None => unit }
  }
  let ms = MutSet[Int].new()
  let mut k = 0
  while k < 40 { ignore(ms.insert(k)); k = k + 1 }
  k = 0
  while k < 40 { if (k & 1) == 0 { ignore(ms.remove(k)) }; k = k + 1 }
  let ssnap = ms.snapshot()
  ignore(ms.insert(2))
  "${p0}/${p1}/${r0}|"
    .concat(fmt_entries(snap1.entries())).concat("|")
    .concat(fmt_entries(m.entries())).concat("|")
    .concat(fmt_entries(bm.entries())).concat("|")
    .concat("${ssnap.len}/${ms.len}/${ssnap.contains(2)}/${ms.contains(2)}")
}

fn push_bad_byte(v: Int) -> Int / {} {
  let bs = Bytes.build { b => b.push_byte(v) }
  bs.len
}

fn s2_bytes_build() -> String / {} {
  let w = 578437695752307201
  let le = Bytes.build { b =>
    b.push_byte(w & 255)
    b.push_byte((w >>> 8) & 255)
    b.push_byte((w >>> 16) & 255)
    b.push_byte((w >>> 24) & 255)
    b.push_byte((w >>> 32) & 255)
    b.push_byte((w >>> 40) & 255)
    b.push_byte((w >>> 48) & 255)
    b.push_byte((w >>> 56) & 255)
    b.push_byte((w >>> 4) & 15)
  }
  let be = Bytes.build { b =>
    b.push_byte((w >>> 56) & 255)
    b.push_byte((w >>> 48) & 255)
    b.push_byte((w >>> 40) & 255)
    b.push_byte((w >>> 32) & 255)
    b.push_byte((w >>> 24) & 255)
    b.push_byte((w >>> 16) & 255)
    b.push_byte((w >>> 8) & 255)
    b.push_byte(w & 255)
  }
  let outer = Bytes.build { ob =>
    let mut i = 0
    while i < 5000 { ob.push_byte(i & 255); i = i + 1 }
    let inner = Bytes.build { ib =>
      let mut j = 0
      while j < 5000 { ib.push_byte((j * 3) & 255); j = j + 1 }
    }
    ob.push_byte(inner.byte_at(4999))
  }
  let e_hi = match recover { push_bad_byte(256) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let e_lo = match recover { push_bad_byte(-1) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  "${le.byte_at(0)},${le.byte_at(7)},${le.byte_at(8)}|${be.byte_at(0)},${be.byte_at(7)}|${outer.len},${outer.byte_at(5000)}|${e_hi}|${e_lo}"
}

fn s3_simd_u8_i32() -> String / {} {
  let u0 = U8x16.from_lanes(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 250)
  let u1 = U8x16.splat(10)
  let us = u0.sat_add(u1).sat_sub(U8x16.splat(3))
  let mut uacc = U8x16.splat(0)
  let mut k = 0
  while k < 4 {
    uacc = uacc.add(U8x16.splat(k + 1))
    k = k + 1
  }
  let um = u0.lt_mask(u1)
  let ubs = um.bitselect(u0, u1).replace(0, 77)
  let raw16 = ubs.to_bytes()
  let ul = U8x16.load_bytes(raw16, 0)
  let u_rt = ul.to_i32x4().to_i64x2().to_f64x2().to_u8x16()
  let e_oob1 = match recover { U8x16.load_bytes(raw16, 1).sum_u64() } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let e_oob2 = match recover { U8x16.load_bytes(raw16, -1).sum_u64() } { .Err(f) => f.primary, .Ok(_) => "ok" }

  let i0 = I32x4.from_lanes(-100, 200, -300, 2147483640)
  let i1 = I32x4.splat(20)
  let isat = i0.sat_add(i1).sat_sub(I32x4.from_lanes(5, 5, 2147483640, 0))
  let ish = I32x4.from_lanes(-16, 32, -64, 128).shr(2).add(I32x4.splat(1).shl(3))
  let iush = I32x4.from_lanes(-16, 32, -64, 128).ushr(28)
  let im = i0.gt_mask(I32x4.splat(0))
  let ibs = im.bitselect(i0, i0.neg()).replace(1, 42)
  let i_rt = ibs.to_u8x16().to_f64x2().to_i64x2().to_i32x4()
  "${us.sum_u64()}/${us.extract(15)}/${uacc.wrapping_sum()}/${u_rt.extract(0)}/${u_rt.sum_u64()}|"
    .concat("${isat.sum_i64()}/${ish.sum_i64()}/${iush.sum_i64()}/${i_rt.extract(1)}/${i_rt.wrapping_sum()}|")
    .concat("${e_oob1}|${e_oob2}")
}

fn fl_fwd(a: MutList[Int], b: MutList[Int], n: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < n { acc = acc.wrapping_add(a[i].wrapping_add(b[i])); i = i + 1 }
  acc
}

fn fl_rev(a: MutList[Int], n: Int) -> Int / Mut {
  let mut i = n - 1
  let mut acc = 0
  while i >= 0 { acc = acc.wrapping_mul(3).wrapping_add(a[i]); i = i - 1 }
  acc
}

fn fl_stride2(a: MutList[Int], n: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < n { acc = acc.wrapping_add(a[i]); i = i + 2 }
  acc
}

fn fl_offset(a: MutList[Int], lim: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < lim { acc = acc.wrapping_add(a[i + 1]); i = i + 1 }
  acc
}

fn fl_cond(a: MutList[Int], b: MutList[Int], n: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < n {
    let av = a[i]
    let bv = b[i]
    if av > bv { acc = acc.wrapping_add(av - bv) } else { acc = acc.wrapping_add(bv - av) }
    i = i + 1
  }
  acc
}

fn fl_2d(a: MutList[Int], base: Int, cols: Int) -> Int / Mut {
  let mut c = 0
  let mut acc = 0
  while c < cols { acc = acc.wrapping_add(a[base + c]); c = c + 1 }
  acc
}

fn fl_imm(xs: List[Int], q: Int) -> Int / {} {
  let mut i = 0
  let mut acc = xs.len * 1000
  while i < xs.len { acc = acc + xs[i]; i = i + 1 }
  match xs.get(q) { .Some(v) => acc + v, .None => acc - 1 }
}

fn s4_fast_loops() -> String / Mut {
  let a = MutList[Int].new()
  let b = MutList[Int].new()
  let mut i = 0
  while i < 6 { a.push((i + 1) * 10); b.push(i * 7); i = i + 1 }
  let ok_vals = "${fl_fwd(a, b, 6)}/${fl_rev(a, 6)}/${fl_rev(a, 0)}/${fl_stride2(a, 6)}/${fl_offset(a, 5)}/${fl_cond(a, b, 6)}/${fl_2d(a, 2, 4)}/${fl_imm([3, 5, 7], 1)}/${fl_imm([], 0)}"
  let e1 = match recover { fl_fwd(a, b, 7) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let e2 = match recover { fl_rev(a, 7) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let e3 = match recover { fl_offset(a, 6) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let e4 = match recover { fl_2d(a, -1, 3) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let e5 = match recover { fl_2d(a, 4, 3) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let big_a = MutList[Int].new(); big_a.push(9223372036854775807)
  let neg_b = MutList[Int].new(); neg_b.push(-5)
  let e6 = match recover { fl_cond(big_a, neg_b, 1) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  ok_vals.concat("|").concat([e1, e2, e3, e4, e5, e6].join(","))
}

fn six_defers(log: Atomic[Int], boom: Bool) -> Int / Mut {
  defer { ignore(log.fetch_add(1)) }
  defer { ignore(log.fetch_add(10)) }
  defer { ignore(log.fetch_add(100)) }
  defer { ignore(log.fetch_add(1000)) }
  let k = 10000
  let m = 100000
  defer { ignore(log.fetch_add(k)) }
  defer { ignore(log.fetch_add(k + m - 10000)) }
  if boom { panic("six_boom") }
  77
}

fn defer_double_panic() -> Int / {} {
  defer { panic("defer_err") }
  panic("primary_err")
}

fn recover_intermediate_cell() -> String / {} {
  let mut st = 1
  let r = match recover {
    st = 2
    if st == 2 { panic("mid_panic") }
    st = 3
    st
  } {
    .Ok(v) => "ok:${v}",
    .Err(f) => f.primary
  }
  "${st}:${r}"
}

fn s5_guards_atomics_dispatch() -> String / Mut {
  let ai = Atomic[Int].new(10)
  ai.store(20)
  let old_fa = ai.fetch_add(5)
  let cas1 = match ai.compare_exchange(25, 99) { .Ok(v) => "ok:${v}", .Err(v) => "err:${v}" }
  let cas2 = match ai.compare_exchange(25, 111) { .Ok(v) => "ok:${v}", .Err(v) => "err:${v}" }
  let ab = Atomic[Bool].new(false)
  let bcas = match ab.compare_exchange(false, true) { .Ok(v) => v, .Err(v) => v }
  let aov = Atomic[Int].new(9223372036854775807)
  let e_aov = match recover { aov.fetch_add(1) } { .Err(f) => f.primary, .Ok(_) => "ok" }

  let dlog = Atomic[Int].new(0)
  let d1 = six_defers(dlog, false)
  let d2 = match recover { six_defers(dlog, true) } { .Err(f) => f.primary, .Ok(_) => "ok" }
  let dp = match recover { defer_double_panic() } {
    .Err(f) => "${f.primary}:${f.suppressed.len}",
    .Ok(_) => "ok"
  }
  let rc = recover_intermediate_cell()

  let c0: fn(Int) -> Int / {} = x => x * 3 + 1
  let bias = 17
  let c1: fn(Int) -> Int / {} = x => x + bias
  let b2 = 5
  let c2: fn(Int) -> Int / {} = x => x * bias + b2
  let fns1: List[fn(Int) -> Int / {}] = [c0, c1, c2]
  let mut s1 = 0
  let mut i = 0
  while i < fns1.len { s1 = s1 + fns1[i](10); i = i + 1 }

  let g0: fn(Int, Int) -> Int / {} = (x, y) => x - y
  let g1: fn(Int, Int) -> Int / {} = (x, y) => x + y + bias
  let g2: fn(Int, Int) -> Int / {} = (_, _) => panic("ind2_boom")
  let fns2: List[fn(Int, Int) -> Int / {}] = [g0, g1, g2]
  let v20 = fns2[0](30, 8)
  let v21 = fns2[1](30, 8)
  let v22 = match recover { fns2[2](1, 2) } { .Err(f) => f.primary, .Ok(_) => "ok" }

  "${old_fa}/${ai.load()}/${cas1}/${cas2}/${bcas}/${ab.load()}/${e_aov}|"
    .concat("${d1}/${d2}/${dlog.load()}/${dp}/${rc}|")
    .concat("${s1}/${v20}/${v21}/${v22}")
}

fn main() -> String / Mut {
  [
    s1_table_order_cow(),
    s2_bytes_build(),
    s3_simd_u8_i32(),
    s4_fast_loops(),
    s5_guards_atomics_dispatch()
  ].join(" || ")
}
""")
                clr_r = run_cmd([keel, "--run-clr", "--file", w65b_src], env=clr_env)
                clr_out = clr_r.stdout.decode("utf-8").replace("\r\n", "\n")
                nat_r = run_cmd([keel, "--run-native", "--file", w65b_src], env=clr_env)
                nat_out = nat_r.stdout.decode("utf-8").replace("\r\n", "\n")
                assert clr_out == nat_out and "six_boom" in clr_out and "primary_err:1" in clr_out and "2:mid_panic" in clr_out, (
                    f"W65B soundness regression failed:\n  clr={clr_out!r}\n  nat={nat_out!r}"
                )
                return 5

            def _run_clr_absdiff_diamond():
                adir = os.path.join(tmp, "absdiff_diamond_clr")
                os.makedirs(adir, exist_ok=True)
                ok_src = os.path.join(adir, "ok.keel")
                ok_dll = os.path.join(adir, "ok.dll")
                write_file(ok_src, _ABSDIFF_OK_SRC)
                run_cmd([keel, "--opt", "--emit-clr", ok_dll, "--file", ok_src], env=clr_env)
                cr = run_cmd([dotnet, ok_dll], env=clr_env)
                got = cr.stdout.decode("utf-8").replace("\r\n", "\n").strip()
                assert got == _ABSDIFF_WANT_OK, f"CLR CheckedAbsDiffDiamond mismatch:\nwant={_ABSDIFF_WANT_OK!r}\ngot={got!r}"
                for cname, call_expr, _ in _ABSDIFF_SPAN_CASES:
                    sp = os.path.join(adir, f"{cname}.keel")
                    dp = os.path.join(adir, f"{cname}.dll")
                    ip = os.path.join(adir, f"{cname}.il")
                    write_file(sp, f"{_ABSDIFF_SPAN_BASE}fn main() -> Int / Mut {{ {call_expr} }}\n")
                    run_cmd([keel, "--opt", "--emit-clr", dp, "--file", sp], env=clr_env)
                    il_txt = open(ip, "r", encoding="utf-8").read()
                    assert "ICAD_T_" in il_txt, f"CLR IL did not emit ICAD diamond for {cname}"
                    m_sub = re.findall(r"ldc\.i4(?:\.s\s+|\s+|\.)(\d+)\s+call int64 \[KeelClrRt\]Keel\.Clr\.Rt::SubI64", il_txt)
                    assert len(m_sub) >= 2 and m_sub[-1] != m_sub[-2], (
                        f"CLR IL missing distinct SubI64 span IDs for {cname}: {m_sub}"
                    )
                    tr = run_cmd([dotnet, dp], env=clr_env, check=False)
                    msg = (tr.stderr + tr.stdout).decode("utf-8", "replace")
                    assert tr.returncode != 0 and "integer overflow" in msg, (
                        f"CLR CheckedAbsDiffDiamond trap mismatch on {cname}: rc={tr.returncode} msg={msg!r}"
                    )
                return 5

            tasks.append(_run_clr_dll)
            tasks.append(_run_clr_w5_soundness)
            tasks.append(_run_clr_w65b_soundness)
            tasks.append(_run_clr_absdiff_diamond)
            for cname, code_src, want_rc, want_err in (
                ("cli_zero", 'fn main(args: List[String]) -> Int = if args.len == 2 { 0 } else { 9 }\n', 0, ""),
                ("cli_seven", 'fn main(args: List[String]) -> Int = 7\n', 7, ""),
                ("cli_trunc", 'fn main(args: List[String]) -> Int = 256\n', 1, ""),
                ("cli_err", 'fn main(args: List[String]) -> Result[Unit, String] = .Err("boom")\n', 1, "boom"),
            ):
                tasks.append(lambda cn=cname, cs=code_src, wr=want_rc, we=want_err: _run_clr_cli(cn, cs, wr, we))
        else:
            if req_clr:
                raise AssertionError("KEEL_REQUIRE_CLR=1 forbids skipping live CLR execution")
            print("[SKIP] live CLR execution (dotnet/ilasm/csc not all installed; IL emit + negative gates verified)", flush=True)

        checks += sum(parallel_call(tasks))
        if req_clr and checks <= 1 + len(positives) + len(negatives):
            raise AssertionError(f"KEEL_REQUIRE_CLR=1 but live CLR checks did not execute (checks={checks})")
    return checks
