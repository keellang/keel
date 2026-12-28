#!/usr/bin/env python3
"""End-to-end regression matrix for Keel Skeg (.skeg) Route 1."""
import argparse
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

REPO = pathlib.Path(__file__).resolve().parent.parent


def make_runner(keel_bin: pathlib.Path):
    env = os.environ.copy()
    env["KEEL_STD_DIR"] = str(REPO / "std")
    env["KEEL_RUNTIME_DIR"] = str(REPO / "runtime" / "native")

    def run(args, cwd=None, timeout=120):
        return subprocess.run(
            args,
            cwd=cwd,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )

    return run


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--keel", required=True, help="Path to self-hosted keel binary")
    args = ap.parse_args()
    keel = pathlib.Path(args.keel).resolve()
    if not keel.is_file():
        print(f"Missing binary: {keel}", file=sys.stderr)
        return 2

    run = make_runner(keel)
    passed = 0
    failed = []

    def check(name, cond, detail=""):
        nonlocal passed
        if cond:
            passed += 1
            print(f"[PASS] {name}")
        else:
            failed.append((name, detail))
            print(f"[FAIL] {name}\n       {detail}")

    tmp = pathlib.Path(tempfile.mkdtemp(prefix="keel_skeg_matrix_"))
    try:
        # 1. Import .skeg with unconditional panic in entry -> succeeds without panicking
        d1 = tmp / "t1_panic_import"
        d1.mkdir()
        (d1 / "lib_s.skeg").write_text(
            'pub fn greet(name: String) -> String / {} = "hi ${name}"\n'
            'panic("should never execute when imported")\n',
            encoding="utf-8",
        )
        (d1 / "app.skeg").write_text(
            'import module lib_s\n'
            'import package std module io\n'
            'io.println(lib_s.greet("keel"))?\n',
            encoding="utf-8",
        )
        r_eval = run([str(keel), str(d1 / "app.skeg")], cwd=d1)
        r_nat = run([str(keel), "run", str(d1 / "app.skeg"), "--native"], cwd=d1)
        check("1a. import .skeg w/ panic entry (eval)", r_eval.returncode == 0 and r_eval.stdout.strip() == "hi keel", f"{r_eval.returncode} {r_eval.stdout!r} {r_eval.stderr!r}")
        check("1b. import .skeg w/ panic entry (native)", r_nat.returncode == 0 and r_nat.stdout.strip() == "hi keel", f"{r_nat.returncode} {r_nat.stdout!r} {r_nat.stderr!r}")

        # 2. Import .skeg with ill-typed entry or missing entry dep fails
        d2 = tmp / "t2_bad_entry"
        d2.mkdir()
        (d2 / "bad_s.skeg").write_text('pub fn ok_fn() -> Int / {} = 42\nlet x: Int = "not an int"\n', encoding="utf-8")
        (d2 / "app.skeg").write_text('import module bad_s\nlet y = bad_s.ok_fn()\n', encoding="utf-8")
        r = run([str(keel), str(d2 / "app.skeg")], cwd=d2)
        check("2a. import .skeg w/ ill-typed entry fails", r.returncode != 0 and "E_TYPE" in (r.stdout + r.stderr), f"{r.returncode} {r.stderr!r}")

        d2b = tmp / "t2b_missing_dep"
        d2b.mkdir()
        (d2b / "bad_dep.skeg").write_text('pub fn ok_fn() -> Int / {} = 1\nnonexistent_entry_fn(1)\n', encoding="utf-8")
        (d2b / "app.skeg").write_text('import module bad_dep\nlet y = bad_dep.ok_fn()\n', encoding="utf-8")
        r = run([str(keel), str(d2b / "app.skeg")], cwd=d2b)
        check("2b. import .skeg w/ missing entry symbol fails", r.returncode != 0, f"{r.returncode} {r.stderr!r}")

        # 3. Importing two .skeg files runs neither; A importing B runs only A
        d3 = tmp / "t3_two_imports"
        d3.mkdir()
        (d3 / "s1.skeg").write_text('import package std module io\npub fn v1() -> String / {} = "one"\nio.println("ENTRY_S1")?\n', encoding="utf-8")
        (d3 / "s2.skeg").write_text('import package std module io\npub fn v2() -> String / {} = "two"\nio.println("ENTRY_S2")?\n', encoding="utf-8")
        (d3 / "runner.keel").write_text('import module s1\nimport module s2\npub fn main() -> Result[Unit, String] / IO = io.println("${s1.v1()}-${s2.v2()}")\n', encoding="utf-8")
        (d3 / "keel.toml").write_text('[package]\nname = "t3"\nversion = "0.1.0"\nsrc_dir = "."\nentry = "runner"\n[dependencies]\nstd = { builtin = "std" }\n', encoding="utf-8")
        r = run([str(keel), "run", "--eval", "--project", str(d3)], cwd=d3)
        check("3a. keel importing two .skeg runs neither entry", r.returncode == 0 and r.stdout.strip() == "one-two", f"{r.returncode} {r.stdout!r} {r.stderr!r}")
        (d3 / "a_runs.skeg").write_text('import module s1\nimport package std module io\nio.println("ENTRY_A:${s1.v1()}")?\n', encoding="utf-8")
        r = run([str(keel), str(d3 / "a_runs.skeg")], cwd=d3)
        check("3b. running A.skeg importing B.skeg runs only A", r.returncode == 0 and r.stdout.strip() == "ENTRY_A:one", f"{r.returncode} {r.stdout!r} {r.stderr!r}")

        # 4. Named fn referencing let, let mut, args, or entry closure rejected with E_NAME
        for label, src_body, needle in [
            ("4a. fn ref immutable let", 'let top = 10\nfn f() -> Int / {} = top\n', "top-level script binding 'top'"),
            ("4b. fn ref mutable let mut", 'let mut m = 1\nfn f() -> Int / {} = m\n', "top-level script binding 'm'"),
            ("4c. fn ref args", 'fn f() -> Int / {} = args.len\n', "top-level script binding 'args'"),
            ("4d. fn calling entry closure (Astra #17)", 'let f: fn() -> Int / {} = () => 1\nfn g() -> Int / {} = f()\n', "E_NAME"),
        ]:
            d4 = tmp / label.replace(" ", "_").replace(".", "").replace("(", "").replace(")", "").replace("#", "")
            d4.mkdir()
            (d4 / "s.skeg").write_text(src_body, encoding="utf-8")
            r = run([str(keel), str(d4 / "s.skeg")], cwd=d4)
            check(label, r.returncode != 0 and needle in (r.stdout + r.stderr), f"{r.returncode} {r.stderr!r}")

        d4e = tmp / "t4e_closure"
        d4e.mkdir()
        (d4e / "s.skeg").write_text('let mut m = 1\nlet f: fn() -> Int / {} = () => m\n', encoding="utf-8")
        r = run([str(keel), str(d4e / "s.skeg")], cwd=d4e)
        check("4e. entry closure capture law (let mut)", r.returncode != 0 and "E_CAPTURE" in (r.stdout + r.stderr), f"{r.returncode} {r.stderr!r}")

        # 5. defer, ?, recover, await, scoped Law 3
        d5 = tmp / "t5_parity"
        d5.mkdir()
        (d5 / "p.skeg").write_text(
            'import package std module io\n'
            'fn compute(n: Int) -> Int / Async = n + 1\n'
            'defer { ignore(io.println("DEFER")) }\n'
            'let v = await compute(41)\n'
            'let rec = recover { panic("oops") }\n'
            'let tag = match rec { .Ok(_) => "ok", .Err(_) => "err" }\n'
            'io.println("VAL=${v}:${tag}")?\n',
            encoding="utf-8",
        )
        r_eval = run([str(keel), str(d5 / "p.skeg")], cwd=d5)
        r_nat = run([str(keel), "run", str(d5 / "p.skeg"), "--native"], cwd=d5)
        exp5 = "VAL=42:err\nDEFER"
        check("5a. defer/recover/await/? parity (eval)", r_eval.returncode == 0 and r_eval.stdout.strip().replace("\r\n", "\n") == exp5, f"{r_eval.returncode} {r_eval.stdout!r} {r_eval.stderr!r}")
        check("5b. defer/recover/await/? parity (native)", r_nat.returncode == 0 and r_nat.stdout.strip().replace("\r\n", "\n") == exp5, f"{r_nat.returncode} {r_nat.stdout!r} {r_nat.stderr!r}")

        d5b = tmp / "t5b_scoped"
        d5b.mkdir()
        (d5b / "law3.skeg").write_text('fn tick() -> Int / Async = 1\nlet _ = Bytes.build { b => let _ = await tick(); b.push_byte(65) }\n', encoding="utf-8")
        r = run([str(keel), str(d5b / "law3.skeg")], cwd=d5b)
        check("5c. scoped Law 3 enforced in script entry", r.returncode != 0 and ("E_SCOPED_ASYNC" in (r.stdout + r.stderr) or "E_CAPTURE" in (r.stdout + r.stderr)), f"{r.returncode} {r.stderr!r}")

        # 6. Early_cutoff + statement-driven pub sig change + rename cache isolation (Astra #6)
        d6 = tmp / "t6_cutoff"
        d6.mkdir()
        cache6 = d6 / "cache"
        (d6 / "keel.toml").write_text('[package]\nname = "t6"\nversion = "0.1.0"\nsrc_dir = "."\nentry = "main"\n[dependencies]\nstd = { builtin = "std" }\n', encoding="utf-8")
        (d6 / "a.skeg").write_text('import package std module io\npub fn num() -> Int / {} = 7\nio.println("MSG_ONE")?\n', encoding="utf-8")
        (d6 / "main.keel").write_text('import module a\npub fn main() -> Result[Unit, String] / IO = io.println("N=${a.num()}")\n', encoding="utf-8")
        r1 = run([str(keel), "run", "--project", str(d6), "--build-cache", str(cache6)], cwd=d6)
        (d6 / "a.skeg").write_text('import package std module io\npub fn num() -> Int / {} = 7\nio.println("MSG_TWO")?\n', encoding="utf-8")
        r2 = run([str(keel), "run", "--project", str(d6), "--build-cache", str(cache6)], cwd=d6)
        check("6a. early_cutoff rebuild succeeds", r1.returncode == 0 and r2.returncode == 0 and r1.stdout.strip() == "N=7" and r2.stdout.strip() == "N=7", f"{r1.returncode}:{r1.stderr!r} {r2.returncode}:{r2.stderr!r}")

        (d6 / "b.skeg").write_text('pub fn id(x) { x }\nlet _ = id("hi")\n', encoding="utf-8")
        (d6 / "main2.keel").write_text('import module b\npub fn main() -> Result[Unit, String] / IO = io.println(b.id("ok"))\n', encoding="utf-8")
        (d6 / "keel.toml").write_text('[package]\nname = "t6"\nversion = "0.1.0"\nsrc_dir = "."\nentry = "main2"\n[dependencies]\nstd = { builtin = "std" }\n', encoding="utf-8")
        r6b1 = run([str(keel), "run", "--project", str(d6), "--build-cache", str(cache6)], cwd=d6)
        (d6 / "b.skeg").write_text('pub fn id(x) { x }\nlet _ = id(42)\n', encoding="utf-8")
        r6b2 = run([str(keel), "run", "--project", str(d6), "--build-cache", str(cache6)], cwd=d6)
        check("6b. stmt-driven pub sig change invalidates downstream", r6b1.returncode == 0 and r6b1.stdout.strip() == "ok" and r6b2.returncode != 0, f"{r6b1.returncode}:{r6b1.stderr!r} {r6b2.returncode}:{r6b2.stderr!r}")

        d6c = tmp / "t6c_rename"
        d6c.mkdir()
        cache6c = d6c / "cache"
        (d6c / "keel.toml").write_text('[package]\nname = "t6c"\nversion = "0.1.0"\nsrc_dir = "."\nentry = "main"\n', encoding="utf-8")
        (d6c / "helper.skeg").write_text('pub fn value() = 1\n', encoding="utf-8")
        (d6c / "main.keel").write_text('import module helper\npub fn main() -> Int / {} = helper.value() - 1\n', encoding="utf-8")
        r6c1 = run([str(keel), "run", "--project", str(d6c), "--build-cache", str(cache6c)], cwd=d6c)
        shutil.move(str(d6c / "helper.skeg"), str(d6c / "helper.keel"))
        r6c2 = run([str(keel), "run", "--project", str(d6c), "--build-cache", str(cache6c)], cwd=d6c)
        check("6c. helper.skeg -> helper.keel rejects stale KSIG (Astra #6)", r6c1.returncode == 0 and r6c2.returncode != 0 and "E_TYPE" in (r6c2.stdout + r6c2.stderr), f"{r6c1.returncode}:{r6c1.stderr!r} {r6c2.returncode}:{r6c2.stderr!r}")

        # 7. Route 1 inference + Astra #4 (const w/ unknown fn), #12 (IO callback), #13 (if/match Result tail)
        d7 = tmp / "t7_infer"
        d7.mkdir()
        (d7 / "ok.skeg").write_text(
            'import package std module io\n'
            'import package std module str\n'
            'pub fn whisper(s) { str.trim(s) }\n'
            'fn forward(x) { whisper(x) }\n'
            'fn id(x) -> Int / {} = x\n'
            'const n = id(1)\n'
            'fn go(cb) = cb()\n'
            'fn act() -> Result[Unit, String] / IO = io.println("${forward(\"  hi  \")}:${n}")\n'
            'fn fail[T]() -> Result[T, String] / {} = .Err("x")\n'
            'go(act)?\n'
            'if true { .Ok(()) } else { fail() }\n',
            encoding="utf-8",
        )
        r_eval = run([str(keel), str(d7 / "ok.skeg")], cwd=d7)
        r_nat = run([str(keel), "run", str(d7 / "ok.skeg"), "--native"], cwd=d7)
        check("7a. Route 1 + #4 + #12 + #13 (eval)", r_eval.returncode == 0 and r_eval.stdout.strip() == "hi:1", f"{r_eval.returncode} {r_eval.stdout!r} {r_eval.stderr!r}")
        check("7b. Route 1 + #4 + #12 + #13 (native)", r_nat.returncode == 0 and r_nat.stdout.strip() == "hi:1", f"{r_nat.returncode} {r_nat.stdout!r} {r_nat.stderr!r}")

        (d7 / "ambig.skeg").write_text('fn id(x) = x\n', encoding="utf-8")
        r = run([str(keel), str(d7 / "ambig.skeg")], cwd=d7)
        check("7c. Route 1 unconstrained fails E_TYPE", r.returncode != 0 and "E_TYPE" in (r.stdout + r.stderr), f"{r.returncode} {r.stderr!r}")

        (d7 / "conflict.skeg").write_text('import package std module str\nfn bad(x) = str.trim(x)\nlet y = bad(123)\n', encoding="utf-8")
        r = run([str(keel), str(d7 / "conflict.skeg")], cwd=d7)
        check("7d. Route 1 conflict fails E_TYPE", r.returncode != 0 and "E_TYPE" in (r.stdout + r.stderr), f"{r.returncode} {r.stderr!r}")

        # 8. Strict .keel + Astra #8 (`for + in`) + collision + Astra #16 (`macro walk() = quote { for ... }`)
        d8 = tmp / "t8_keel"
        d8.mkdir()
        (d8 / "bad.keel").write_text('io.println("oops")\n', encoding="utf-8")
        r = run([str(keel), "--file", str(d8 / "bad.keel")], cwd=d8)
        check("8a. ordinary .keel rejects top-level expr", r.returncode != 0 and "E_PARSE" in (r.stdout + r.stderr), f"{r.returncode} {r.stderr!r}")

        (d8 / "for_in_vars.keel").write_text('pub fn main() -> Int / {} { let for = 1; let in = 2; for + in }\n', encoding="utf-8")
        r = run([str(keel), "--file", str(d8 / "for_in_vars.keel")], cwd=d8)
        check("8b. contextual let for/in; for + in (Astra #8)", r.returncode == 0 and "value: 3" in r.stdout, f"{r.returncode} {r.stdout!r} {r.stderr!r}")

        d8b = tmp / "t8b_collision"
        d8b.mkdir()
        (d8b / "dup.keel").write_text('pub fn x() -> Int / {} = 1\n', encoding="utf-8")
        (d8b / "dup.skeg").write_text('pub fn x() -> Int / {} = 2\n', encoding="utf-8")
        r = run([str(keel), str(d8b / "dup.skeg")], cwd=d8b)
        check("8c. foo.keel + foo.skeg collision rejected", r.returncode != 0 and "E_DUPLICATE" in (r.stdout + r.stderr), f"{r.returncode} {r.stderr!r}")

        d8c = tmp / "t8c_macro_for"
        d8c.mkdir()
        (d8c / "mf.skeg").write_text('macro walk() = quote { for x in [1] { unit } }\nwalk!()\n', encoding="utf-8")
        r = run([str(keel), str(d8c / "mf.skeg")], cwd=d8c)
        check("8d. macro quote with for-in works (Astra #16)", r.returncode == 0, f"{r.returncode} {r.stdout!r} {r.stderr!r}")

        # 9. CLI: shebang, args, --native after --, --project rejected (#18), -o self rejected (#3), --run-eval (#19), --emit-llvm-units (#20), --cfg cache (#7)
        d9 = tmp / "t9_cli"
        d9.mkdir()
        (d9 / "echo_args.skeg").write_text('#!/usr/bin/env keel\nimport package std module io\nfor a in args { io.println("ARG:${a}")? }\n', encoding="utf-8")
        r_eval = run([str(keel), str(d9 / "echo_args.skeg"), "--", "--native", "hello"], cwd=d9)
        r_nat = run([str(keel), "run", str(d9 / "echo_args.skeg"), "--native", "--", "--native", "hello"], cwd=d9)
        exe = d9 / ("echo_args.exe" if os.name == "nt" else "echo_args")
        r_bld = run([str(keel), "build", str(d9 / "echo_args.skeg"), "-o", str(exe)], cwd=d9)
        r_exe = run([str(exe), "--native", "hello"], cwd=d9) if r_bld.returncode == 0 else r_bld
        exp9 = "ARG:--native\nARG:hello"
        check("9a. shebang + args + --native after -- (eval)", r_eval.returncode == 0 and r_eval.stdout.strip().replace("\r\n", "\n") == exp9, f"{r_eval.returncode} {r_eval.stdout!r} {r_eval.stderr!r}")
        check("9b. shebang + args + --native after -- (native)", r_nat.returncode == 0 and r_nat.stdout.strip().replace("\r\n", "\n") == exp9, f"{r_nat.returncode} {r_nat.stdout!r} {r_nat.stderr!r}")
        check("9c. keel build foo.skeg -o out + run", r_bld.returncode == 0 and r_exe.returncode == 0 and r_exe.stdout.strip().replace("\r\n", "\n") == exp9, f"{r_bld.returncode}:{r_bld.stderr!r} {r_exe.returncode}:{r_exe.stdout!r}")

        r_ll_self = run([str(keel), "--emit-llvm", str(d9 / "echo_args.skeg"), "--file", str(d9 / "echo_args.skeg")], cwd=d9)
        check("9d2. --emit-llvm x.skeg --file x.skeg rejected (Astra R2 #3)", r_ll_self.returncode != 0, f"{r_ll_self.returncode} {r_ll_self.stderr!r}")

        r_self = run([str(keel), "build", "--wasm", "-o", str(d9 / "echo_args.skeg"), str(d9 / "echo_args.skeg")], cwd=d9)
        check("9d. build -o self rejected (Astra #3)", r_self.returncode != 0, f"{r_self.returncode} {r_self.stderr!r}")

        r_proj = run([str(keel), "run", "--project", str(d9), str(d9 / "echo_args.skeg")], cwd=d9)
        check("9e. run --project foo.skeg rejected (Astra #18)", r_proj.returncode != 0, f"{r_proj.returncode} {r_proj.stderr!r}")

        r_re = run([str(keel), "--run-eval", "--file", str(d9 / "echo_args.skeg")], cwd=d9)
        check("9f. --run-eval --file foo.skeg works (Astra #19)", r_re.returncode == 0, f"{r_re.returncode} {r_re.stdout!r} {r_re.stderr!r}")

        units_dir = d9 / "units_out"
        r_lu = run([str(keel), "--emit-llvm-units", str(units_dir), "--file", str(d9 / "echo_args.skeg")], cwd=d9)
        check("9g. --emit-llvm-units --file foo.skeg works (Astra #20)", r_lu.returncode == 0 and (units_dir / "manifest.txt").is_file(), f"{r_lu.returncode} {r_lu.stderr!r}")

        # 9h. --cfg cache isolation (Astra #7)
        cache9 = d9 / "cfg_cache"
        (d9 / "cfg_t.skeg").write_text(
            'import package std module io\n'
            '#[cfg(foo)]\nfn v() -> Int / {} = 1\n'
            '#[cfg(not(foo))]\nfn v() -> Int / {} = 2\n'
            'io.println("V=${v()}")?\n',
            encoding="utf-8",
        )
        rc1 = run([str(keel), "run", str(d9 / "cfg_t.skeg"), "--native", "--build-cache", str(cache9)], cwd=d9)
        rc2 = run([str(keel), "run", str(d9 / "cfg_t.skeg"), "--native", "--cfg", "foo", "--build-cache", str(cache9)], cwd=d9)
        check("9h. --cfg toggles native cache key (Astra #7)", rc1.returncode == 0 and rc1.stdout.strip() == "V=2" and rc2.returncode == 0 and rc2.stdout.strip() == "V=1", f"{rc1.stdout!r} {rc2.stdout!r} {rc2.stderr!r}")

        # 10. for-in loop edge cases + $for_* hygiene (Astra #15)
        d10 = tmp / "t10_for"
        d10.mkdir()
        (d10 / "loops.skeg").write_text(
            'import package std module io\n'
            'let mut sum = 0\n'
            'for i in 0..<5 { if i == 2 { continue }; sum = sum + i }\n'
            'let mut inc = 0\n'
            'for i in 1..3 { inc = inc + i }\n'
            'let mut empty_c = 0\n'
            'for i in 5..3 { empty_c = empty_c + 1 }\n'
            'let mut max_c = 0\n'
            'for _ in 9223372036854775807..9223372036854775807 { max_c = max_c + 1 }\n'
            'let mut pairs = 0\n'
            'for (a, b) in [(1, 2), (3, 4)] { pairs = pairs + a * b }\n'
            'io.println("${sum},${inc},${empty_c},${max_c},${pairs}")?\n',
            encoding="utf-8",
        )
        r_eval = run([str(keel), str(d10 / "loops.skeg")], cwd=d10)
        r_nat = run([str(keel), "run", str(d10 / "loops.skeg"), "--native"], cwd=d10)
        check("10a. for-in edge cases (eval)", r_eval.returncode == 0 and r_eval.stdout.strip() == "8,6,0,1,14", f"{r_eval.returncode} {r_eval.stdout!r} {r_eval.stderr!r}")
        check("10b. for-in edge cases (native)", r_nat.returncode == 0 and r_nat.stdout.strip() == "8,6,0,1,14", f"{r_nat.returncode} {r_nat.stdout!r} {r_nat.stderr!r}")

        (d10 / "clobber.skeg").write_text('for x in [1] { __for_idx_0 = 0 }\n', encoding="utf-8")
        r = run([str(keel), str(d10 / "clobber.skeg")], cwd=d10)
        check("10c. loop temp __for_idx_0 cannot be clobbered (Astra #15)", r.returncode != 0, f"{r.returncode} {r.stderr!r}")

        # 11. Dogfood scripts + Astra #10, #11, #22
        r_asm_eval = run([str(keel), str(REPO / "bootstrap" / "assemble.skeg"), "--", "--check"], cwd=REPO)
        r_asm_nat = run([str(keel), "run", str(REPO / "bootstrap" / "assemble.skeg"), "--native", "--", "--check"], cwd=REPO)
        check("11a. assemble.skeg --check (eval)", r_asm_eval.returncode == 0 and "OK" in r_asm_eval.stdout, f"{r_asm_eval.returncode} {r_asm_eval.stderr!r}")
        check("11b. assemble.skeg --check (native)", r_asm_nat.returncode == 0 and "OK" in r_asm_nat.stdout, f"{r_asm_nat.returncode} {r_asm_nat.stderr!r}")

        d12 = tmp / "t12_sync"
        (d12 / "sc" / "bucket").mkdir(parents=True)
        (d12 / "sc" / "bucket" / "keel.json").write_text(
            '{\n'
            '    "version": "1.0.0",\n'
            '    "architecture": {\n'
            '        "64bit": {\n'
            '            "url": "https://github.com/keellang/keel/releases/download/v1.0.0/keel-1.0.0-x86_64-pc-windows-msvc.zip",\n'
            '            "hash": "2222222222222222222222222222222222222222222222222222222222222222",\n'
            '            "extract_dir": "keel-1.0.0-x86_64-pc-windows-msvc"\n'
            '        }\n'
            '    },\n'
            '    "autoupdate": {\n'
            '        "architecture": {\n'
            '            "64bit": {\n'
            '                "url": "https://example.com/keel-$version.zip"\n'
            '            }\n'
            '        }\n'
            '    }\n'
            '}\n',
            encoding="utf-8",
        )
        (d12 / "sums.txt").write_text(
            "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc  keel-1.2.3-x86_64-pc-windows-msvc.zip\n"
            "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd  keel-1.2.3-x86_64-pc-windows-msvc.zip backup\n",
            encoding="utf-8",
        )
        r_sync = run([str(keel), str(REPO / "scripts" / "sync_package_manifests.skeg"), "--", "--tag", "v1.2.3", "--sums", str(d12 / "sums.txt"), "--scoop-dir", str(d12 / "sc")], cwd=REPO)
        scoop_out = (d12 / "sc" / "bucket" / "keel.json").read_text(encoding="utf-8")
        check("11c. sync_package_manifests.skeg scoop autoupdate + split-once (Astra #11/#22)", r_sync.returncode == 0 and "v1.2.3" in scoop_out and "https://example.com/keel-$version.zip" in scoop_out, f"{r_sync.returncode} {r_sync.stderr!r}")

        # 12. Cross-package omitted-pub vs explicit .skeg + macro boundary
        d13 = tmp / "t13_xpkg"
        (d13 / "dep_omit").mkdir(parents=True)
        (d13 / "dep_exp").mkdir(parents=True)
        (d13 / "app_omit").mkdir(parents=True)
        (d13 / "app_exp").mkdir(parents=True)
        (d13 / "dep_omit" / "keel.toml").write_text('[package]\nname = "dep_omit"\nversion = "0.1.0"\nsrc_dir = "."\nlib = "lib"\n', encoding="utf-8")
        (d13 / "dep_omit" / "lib.skeg").write_text('pub fn f(x: Int) = x + 1\n', encoding="utf-8")
        (d13 / "app_omit" / "keel.toml").write_text('[package]\nname = "app_omit"\nversion = "0.1.0"\nsrc_dir = "."\nentry = "main"\n[dependencies]\ndep_omit = { path = "../dep_omit" }\n', encoding="utf-8")
        (d13 / "app_omit" / "main.keel").write_text('import package dep_omit\npub fn main() -> Int / {} = dep_omit.f(1)\n', encoding="utf-8")
        r_omit = run([str(keel), "check", "--project", str(d13 / "app_omit")], cwd=d13)
        check("12a. cross-package omitted-pub .skeg rejected", r_omit.returncode != 0 and "E_PUB_EFFECT" in (r_omit.stdout + r_omit.stderr), f"{r_omit.returncode} {r_omit.stderr!r}")

        (d13 / "dep_exp" / "keel.toml").write_text('[package]\nname = "dep_exp"\nversion = "0.1.0"\nsrc_dir = "."\nlib = "lib"\n', encoding="utf-8")
        (d13 / "dep_exp" / "lib.skeg").write_text('pub fn f(x: Int) -> Int / {} = x + 1\n', encoding="utf-8")
        (d13 / "app_exp" / "keel.toml").write_text('[package]\nname = "app_exp"\nversion = "0.1.0"\nsrc_dir = "."\nentry = "main"\n[dependencies]\ndep_exp = { path = "../dep_exp" }\n', encoding="utf-8")
        (d13 / "app_exp" / "main.keel").write_text('import package dep_exp\npub fn main() -> Int / {} = dep_exp.f(1)\n', encoding="utf-8")
        r_exp = run([str(keel), "check", "--project", str(d13 / "app_exp")], cwd=d13)
        check("12b. cross-package explicit .skeg succeeds", r_exp.returncode == 0, f"{r_exp.returncode} {r_exp.stderr!r}")

        # 13. std safety checks (pure predicate — never call remove_dir_all on real host root!) (Astra #1/#21/#24)
        d14 = tmp / "t14_std"
        d14.mkdir()
        disp_str = str(d14 / "disposable").replace("\\", "/")
        (d14 / "std_safety.skeg").write_text(
            'import package std module io\n'
            'import package std module fs\n'
            'import package std module path\n'
            'let p_posix = fs.is_protected_root("./", false) && fs.is_protected_root("sub/..", false) && fs.is_protected_root("/.", false) && !fs.is_protected_root("tmp/ok", false)\n'
            'let p_win = fs.is_protected_root("\\\\\\\\.\\\\UNC\\\\server\\\\share", true) && fs.is_protected_root("\\\\\\\\?\\\\Unc\\\\server\\\\share", true) && fs.is_protected_root("C:\\\\.", true) && !fs.is_protected_root("C:\\\\tmp\\\\ok", true)\n'
            'let p1 = path.with_ext("C:\\\\a.b\\\\README", "txt")\n'
            'let p2 = path.with_ext("a.b\\\\README", "txt")\n'
            f'let disp = "{disp_str}"\n'
            'fs.create_dir_all(disp)?\n'
            'fs.write_text(path.join(disp, "x.txt"), "ok")?\n'
            'fs.remove_dir_all(disp)?\n'
            'let gone = !fs.exists(disp)?\n'
            'io.println("${p_posix}:${p_win}:${gone}:${p1}:${p2}")?\n',
            encoding="utf-8",
        )
        r_std = run([str(keel), str(d14 / "std_safety.skeg")], cwd=d14)
        check("13. std is_protected_root, disposable rm_rf & path.with_ext (Astra #1/#21/#24)", r_std.returncode == 0 and r_std.stdout.strip() == "true:true:true:C:\\a.b\\README.txt:a.b\\README.txt", f"{r_std.returncode} {r_std.stdout!r} {r_std.stderr!r}")

        # 13b. macro quote [mut for mut in [1]] (Astra R2 #16)
        d14b = tmp / "t14b_mac_mut"
        d14b.mkdir()
        (d14b / "mm.skeg").write_text('macro mk() = quote { [mut for mut in [1]] }\nlet xs = mk!()\n', encoding="utf-8")
        r_mm = run([str(keel), str(d14b / "mm.skeg")], cwd=d14b)
        check("13b. macro quote [mut for mut in [1]] works (Astra R2 #16)", r_mm.returncode == 0, f"{r_mm.returncode} {r_mm.stdout!r} {r_mm.stderr!r}")

        # 13c. tail if/match with await async.scope first + .Ok(()) (Astra R2/R3 #13)
        d14c = tmp / "t14c_scope_tail"
        d14c.mkdir()
        (d14c / "st.skeg").write_text(
            'fn fail[T]() -> Result[T, String] / {} = .Err("x")\n'
            'if false { await async.scope { _ => fail() } } else { .Ok(()) }\n',
            encoding="utf-8",
        )
        r_st = run([str(keel), str(d14c / "st.skeg")], cwd=d14c)
        check("13c. tail if false { await async.scope { _ => fail() } } else { .Ok(()) } (Astra R2 #13)", r_st.returncode == 0, f"{r_st.returncode} {r_st.stdout!r} {r_st.stderr!r}")

        (d14c / "stm.skeg").write_text(
            'fn fail[T]() -> Result[T, String] / {} = .Err("x")\n'
            'match 0 { 1 => await async.scope { _ => fail() }, _ => .Ok(()) }\n',
            encoding="utf-8",
        )
        r_stm = run([str(keel), str(d14c / "stm.skeg")], cwd=d14c)
        check("13d. tail match with await async.scope first (Astra R3 #13)", r_stm.returncode == 0, f"{r_stm.returncode} {r_stm.stdout!r} {r_stm.stderr!r}")

        # 13e. --emit-header x.skeg --file x.skeg rejected (Astra R3 #3)
        r_hdr = run([str(keel), "--emit-header", str(d9 / "echo_args.skeg"), "--file", str(d9 / "echo_args.skeg"), "--c-prefix", "demo"], cwd=d9)
        check("13e. --emit-header x.skeg --file x.skeg rejected (Astra R3 #3)", r_hdr.returncode != 0, f"{r_hdr.returncode} {r_hdr.stderr!r}")

        # 13f. Sendable callback forwarding with capture-free lambda (Astra R3 #12)
        (d14c / "send_cb.skeg").write_text(
            'fn run_send(cb: Sendable fn() -> Int / {}) -> Int / {} = cb()\n'
            'fn fwd(cb) = run_send(cb)\n'
            'let _ = fwd(() => 42)\n',
            encoding="utf-8",
        )
        r_scb = run([str(keel), str(d14c / "send_cb.skeg")], cwd=d14c)
        check("13f. Sendable callback forwarding w/ capture-free lambda (Astra R3 #12)", r_scb.returncode == 0, f"{r_scb.returncode} {r_scb.stdout!r} {r_scb.stderr!r}")

        # 13g. Sendable rejected when tuple captures MutList (Astra R4 #12)
        (d14c / "tuple_cap.skeg").write_text(
            'fn go(cb) = cb()\n'
            'let xs: MutList[Int] = MutList[Int].new()\n'
            'let p: (MutList[Int], Int) = (xs, 7)\n'
            'fn named() -> Int / {} = 1\n'
            'let _ = go(named)\n'
            'let _ = go(() => p.1)\n',
            encoding="utf-8",
        )
        r_tc = run([str(keel), str(d14c / "tuple_cap.skeg")], cwd=d14c)
        check("13g. tuple capturing MutList is non-Sendable (Astra R4 #12)", r_tc.returncode == 0, f"{r_tc.returncode} {r_tc.stdout!r} {r_tc.stderr!r}")

        # 13h. match with await async.scope first and typed Result local (Astra R4 #13)
        (d14c / "stm_var.skeg").write_text(
            'fn fail[T]() -> Result[T, String] / {} = .Err("x")\n'
            'let res: Result[Unit, String] = .Ok(())\n'
            'match 0 { 1 => await async.scope { _ => fail() }, _ => res }\n',
            encoding="utf-8",
        )
        r_stmv = run([str(keel), str(d14c / "stm_var.skeg")], cwd=d14c)
        check("13h. tail match with await async.scope + typed Result local (Astra R4 #13)", r_stmv.returncode == 0, f"{r_stmv.returncode} {r_stmv.stdout!r} {r_stmv.stderr!r}")

        # 13i. Sendable capture deferred while captured param is unresolved (Astra R5 #12)
        (d14c / "send_defer.skeg").write_text(
            'fn run_send(cb: Sendable fn() -> Int / {}) -> Int / {} = cb()\n'
            'fn fwd(cb) = run_send(cb)\n'
            'fn wrap(x) = fwd(() => { let _ = x; 42 })\n'
            'let _ = wrap(1)\n',
            encoding="utf-8",
        )
        r_sd = run([str(keel), str(d14c / "send_defer.skeg")], cwd=d14c)
        check("13i. Sendable capture deferred until param resolved (Astra R5 #12)", r_sd.returncode == 0, f"{r_sd.returncode} {r_sd.stdout!r} {r_sd.stderr!r}")

        # 13j. Unit local/pattern shadowing outer Result must not force Result on async.scope (Astra R5 #13)
        (d14c / "stm_shadow_blk.skeg").write_text(
            'let res: Result[Unit, String] = .Ok(())\n'
            'match 0 { 1 => await async.scope { _ => () }, _ => { let res = (); res } }\n',
            encoding="utf-8",
        )
        r_ssb = run([str(keel), str(d14c / "stm_shadow_blk.skeg")], cwd=d14c)
        check("13j-a. tail match block let shadowing outer Result (Astra R5 #13)", r_ssb.returncode == 0, f"{r_ssb.returncode} {r_ssb.stdout!r} {r_ssb.stderr!r}")

        (d14c / "stm_shadow_pat.skeg").write_text(
            'let res: Result[Unit, String] = .Ok(())\n'
            'match 0 { 1 => await async.scope { _ => () }, _ => match () { res => res } }\n',
            encoding="utf-8",
        )
        r_ssp = run([str(keel), str(d14c / "stm_shadow_pat.skeg")], cwd=d14c)
        check("13j-b. tail match pattern binding shadowing outer Result (Astra R5 #13)", r_ssp.returncode == 0, f"{r_ssp.returncode} {r_ssp.stdout!r} {r_ssp.stderr!r}")

        (d14c / "stm_shadow_arm.skeg").write_text(
            'let res: Result[Unit, String] = .Ok(())\n'
            'match (0, ()) { (1, _) => await async.scope { _ => () }, (0, res) => res, _ => () }\n',
            encoding="utf-8",
        )
        r_ssa = run([str(keel), str(d14c / "stm_shadow_arm.skeg")], cwd=d14c)
        check("13j-c. tail match outer Result shadowed directly by arm pattern (Astra R5 #13)", r_ssa.returncode == 0, f"{r_ssa.returncode} {r_ssa.stdout!r} {r_ssa.stderr!r}")

        (d14c / "send_defer_bad.skeg").write_text(
            'fn run_send(cb: Sendable fn() -> Int / {}) -> Int / {} = cb()\n'
            'fn fwd(cb) = run_send(cb)\n'
            'fn wrap(x) = fwd(() => { let _ = x; 42 })\n'
            'let xs: MutList[Int] = MutList[Int].new()\n'
            'let _ = wrap(xs)\n',
            encoding="utf-8",
        )
        r_sdb = run([str(keel), str(d14c / "send_defer_bad.skeg")], cwd=d14c)
        check("13i-b. Sendable deferred capture still rejects MutList (Astra R5 #12)", r_sdb.returncode != 0, f"{r_sdb.returncode} {r_sdb.stdout!r} {r_sdb.stderr!r}")

        # 13k. Sendable-only deferral does not stall return-type inference (Astra R6 #12a)
        (d14c / "send_fp_nostall.skeg").write_text(
            'fn go(cb) = cb()\n'
            'fn wrap(x) = x + go(() => { let _ = x; 42 })\n'
            'let _ = wrap\n',
            encoding="utf-8",
        )
        r_sfn = run([str(keel), str(d14c / "send_fp_nostall.skeg")], cwd=d14c)
        check("13k-a. pending Sendable preserves callback ret/eff (Astra R6 #12a)", r_sfn.returncode == 0, f"{r_sfn.returncode} {r_sfn.stdout!r} {r_sfn.stderr!r}")

        # 13k-b. Pending state preserved through structural tuple binding (Astra R6 #12b)
        (d14c / "send_tuple_pending.skeg").write_text(
            'fn run_send(cb: Sendable fn() -> Int / {}) -> Int / {} = cb()\n'
            'fn fwd(cb) = run_send(cb)\n'
            'fn wrap(x) = {\n'
            '  let p = (x, 0)\n'
            '  fwd(() => { let _ = p; 42 })\n'
            '}\n'
            'let _ = wrap(1)\n',
            encoding="utf-8",
        )
        r_stp = run([str(keel), str(d14c / "send_tuple_pending.skeg")], cwd=d14c)
        check("13k-b. pending Sendable preserved via tuple binding (Astra R6 #12b)", r_stp.returncode == 0, f"{r_stp.returncode} {r_stp.stdout!r} {r_stp.stderr!r}")

        (d14c / "send_tuple_bad.skeg").write_text(
            'fn run_send(cb: Sendable fn() -> Int / {}) -> Int / {} = cb()\n'
            'fn fwd(cb) = run_send(cb)\n'
            'fn wrap(x) = {\n'
            '  let p = (x, 0)\n'
            '  fwd(() => { let _ = p; 42 })\n'
            '}\n'
            'let xs: MutList[Int] = MutList[Int].new()\n'
            'let _ = wrap(xs)\n',
            encoding="utf-8",
        )
        r_stpb = run([str(keel), str(d14c / "send_tuple_bad.skeg")], cwd=d14c)
        check("13k-c. pending tuple binding still rejects MutList (Astra R6 #12b)", r_stpb.returncode != 0, f"{r_stpb.returncode} {r_stpb.stdout!r} {r_stpb.stderr!r}")

        # 13l. Forward local-fn shadowing does not falsely capture outer MutList (Astra R6 P3)
        (d14c / "send_fwd_local.skeg").write_text(
            'fn run_send(cb: Sendable fn() -> Int / {}) -> Int / {} = cb()\n'
            'fn fwd(cb) = run_send(cb)\n'
            'let h: MutList[Int] = MutList[Int].new()\n'
            'let _ = fwd(() => {\n'
            '  let v = h()\n'
            '  fn h() -> Int / {} = 42\n'
            '  v\n'
            '})\n',
            encoding="utf-8",
        )
        r_sfl = run([str(keel), str(d14c / "send_fwd_local.skeg")], cwd=d14c)
        check("13l. forward local-fn shadowing outer MutList stays Sendable (Astra R6 P3)", r_sfl.returncode == 0, f"{r_sfl.returncode} {r_sfl.stdout!r} {r_sfl.stderr!r}")

        # 13m. Block let shadowing outer Result with another Result keeps hint (Astra R6 #13)
        (d14c / "stm_res_shadow_res.skeg").write_text(
            'fn fail[T]() -> Result[T, String] / {} = .Err("x")\n'
            'let res: Result[Unit, String] = .Ok(())\n'
            'match 0 { 1 => await async.scope { _ => fail() }, _ => { let res: Result[Unit, String] = .Ok(()); res } }\n',
            encoding="utf-8",
        )
        r_rsr = run([str(keel), str(d14c / "stm_res_shadow_res.skeg")], cwd=d14c)
        check("13m-a. tail match block let Result shadowing outer Result keeps hint (Astra R6 #13)", r_rsr.returncode == 0, f"{r_rsr.returncode} {r_rsr.stdout!r} {r_rsr.stderr!r}")

        (d14c / "if_res_shadow_res.skeg").write_text(
            'fn fail[T]() -> Result[T, String] / {} = .Err("x")\n'
            'let res = ()\n'
            'if false { await async.scope { _ => fail() } } else { let res: Result[Unit, String] = .Ok(()); res }\n',
            encoding="utf-8",
        )
        r_irsr = run([str(keel), str(d14c / "if_res_shadow_res.skeg")], cwd=d14c)
        check("13m-b. tail if block let Result shadowing outer Unit keeps hint (Astra R6 #13)", r_irsr.returncode == 0, f"{r_irsr.returncode} {r_irsr.stdout!r} {r_irsr.stderr!r}")

        # 13n. Astra Round 7 #12/#13 regressions
        (d14c / "send_take_go.skeg").write_text(
            'fn go(cb) -> Int / {} = cb()\n'
            'fn wrap(x) = go(() => { let _ = x; 42 })\n'
            'fn take(h) = ()\n'
            'let _ = wrap(1)\n'
            'let _ = take(go)\n',
            encoding="utf-8",
        )
        r_n1 = run([str(keel), str(d14c / "send_take_go.skeg")], cwd=d14c)
        check("13n-1. pending Sendable does not leak via fn_entry_as_val (Astra R7 #1)", r_n1.returncode == 0, f"{r_n1.returncode} {r_n1.stdout!r} {r_n1.stderr!r}")

        (d14c / "send_middle.skeg").write_text(
            'fn run_send(cb: Sendable fn() -> Int / {}) -> Int / {} = cb()\n'
            'fn fwd(cb) = run_send(cb)\n'
            'fn middle(cb) = fwd(() => cb())\n'
            'fn wrap(x) = middle(() => { let _ = x; 42 })\n'
            'let _ = wrap(1)\n',
            encoding="utf-8",
        )
        r_n2 = run([str(keel), str(d14c / "send_middle.skeg")], cwd=d14c)
        check("13n-2. pending root bit checked across middle wrapper (Astra R7 #2)", r_n2.returncode == 0, f"{r_n2.returncode} {r_n2.stdout!r} {r_n2.stderr!r}")

        (d14c / "send_ctx_fn.skeg").write_text(
            'fn run_send(cb: Sendable fn() -> Int / {}) -> Int / {} = cb()\n'
            'fn wrap(x) = {\n'
            '  let p = (x, 0)\n'
            '  let _: fn() -> Int / {} = p.0\n'
            '  run_send(p.0)\n'
            '}\n'
            'let _ = wrap(() => 42)\n',
            encoding="utf-8",
        )
        r_n3 = run([str(keel), str(d14c / "send_ctx_fn.skeg")], cwd=d14c)
        check("13n-3. contextual fn annotation does not force non-Sendable (Astra R7 #3)", r_n3.returncode == 0, f"{r_n3.returncode} {r_n3.stdout!r} {r_n3.stderr!r}")

        (d14c / "if_unreach_res.skeg").write_text(
            'if true { await async.scope { _ => () } } else { let r: Result[Unit, String] = panic("x"); r }\n',
            encoding="utf-8",
        )
        r_n4a = run([str(keel), str(d14c / "if_unreach_res.skeg")], cwd=d14c)
        check("13n-4a. unreachable Result tail in if does not hint async.scope (Astra R7 #4)", r_n4a.returncode == 0, f"{r_n4a.returncode} {r_n4a.stdout!r} {r_n4a.stderr!r}")

        (d14c / "match_unreach_res.skeg").write_text(
            'match 0 { 0 => await async.scope { _ => () }, _ => { let r: Result[Unit, String] = panic("x"); r } }\n',
            encoding="utf-8",
        )
        r_n4b = run([str(keel), str(d14c / "match_unreach_res.skeg")], cwd=d14c)
        check("13n-4b. unreachable Result tail in match does not hint async.scope (Astra R7 #4)", r_n4b.returncode == 0, f"{r_n4b.returncode} {r_n4b.stdout!r} {r_n4b.stderr!r}")

        (d14c / "send_if_pending.skeg").write_text(
            'fn go(cb) = cb()\n'
            'fn wrap(x) = x + go(if true { () => { let _ = x; 42 } } else { () => { let _ = x; 42 } })\n'
            'let _ = wrap\n',
            encoding="utf-8",
        )
        r_n5 = run([str(keel), str(d14c / "send_if_pending.skeg")], cwd=d14c)
        check("13n-5. if merging two pending lambdas preserves ret/eff (Astra R7 #5)", r_n5.returncode == 0, f"{r_n5.returncode} {r_n5.stdout!r} {r_n5.stderr!r}")

        (d14c / "send_tuple_later.skeg").write_text(
            'fn run_send(cb: Sendable fn() -> Int / {}) -> Int / {} = cb()\n'
            'fn fwd(cb) = run_send(cb)\n'
            'fn wrap(x) = {\n'
            '  let p = (x, later())\n'
            '  fwd(() => { let _ = p; 42 })\n'
            '}\n'
            'fn later() = 0\n'
            'let _ = wrap(1)\n',
            encoding="utf-8",
        )
        r_n6 = run([str(keel), str(d14c / "send_tuple_later.skeg")], cwd=d14c)
        check("13n-6. tuple with unresolved later() call preserves pending Sendable (Astra R7 #6)", r_n6.returncode == 0, f"{r_n6.returncode} {r_n6.stdout!r} {r_n6.stderr!r}")

        (d14c / "if_call_res_hint.skeg").write_text(
            'fn fail[T]() -> Result[T, String] / {} = .Err("x")\n'
            'fn ok() -> Result[Unit, String] / {} = .Ok(())\n'
            'let res = ()\n'
            'if false { await async.scope { _ => fail() } } else { let res = ok(); res }\n',
            encoding="utf-8",
        )
        r_n7 = run([str(keel), str(d14c / "if_call_res_hint.skeg")], cwd=d14c)
        check("13n-7. unannotated let res = ok() discovered as Result hint (Astra R7 #7)", r_n7.returncode == 0, f"{r_n7.returncode} {r_n7.stdout!r} {r_n7.stderr!r}")

        # 13o. Astra Round 8 #1..#7 + EBLocalFn regressions
        (d14c / "r8_1_publish.skeg").write_text(
            'fn go(cb) -> Int / {} = cb()\n'
            'fn wrap(x) = go(() => { let _ = x; 42 })\n'
            'fn take(h) = ()\n'
            'let _ = go(() => 42)\n'
            'let _ = take(go)\n'
            'let _ = wrap(MutList[Int].new())\n',
            encoding="utf-8",
        )
        r_o1 = run([str(keel), str(d14c / "r8_1_publish.skeg")], cwd=d14c)
        check("13o-1. defer fn_entry_as_val with fn param until Phase 2 (Astra R8 #1)", r_o1.returncode == 0, f"{r_o1.returncode} {r_o1.stdout!r} {r_o1.stderr!r}")

        (d14c / "r8_2_tuple_cb.skeg").write_text(
            'fn run_send(cb: Sendable fn() -> Int / {}) -> Int / {} = cb()\n'
            'fn fwd(cb) = run_send(cb)\n'
            'fn wrap(cb) = {\n'
            '  let _: fn() -> Int / {} = cb\n'
            '  let p = (cb, 0)\n'
            '  fwd(() => p.0())\n'
            '}\n'
            'let _ = wrap(() => 42)\n',
            encoding="utf-8",
        )
        r_o2 = run([str(keel), str(d14c / "r8_2_tuple_cb.skeg")], cwd=d14c)
        check("13o-2. pending cb inside tuple stays EBPending (Astra R8 #2)", r_o2.returncode == 0, f"{r_o2.returncode} {r_o2.stdout!r} {r_o2.stderr!r}")

        (d14c / "r8_3_ctx_take.skeg").write_text(
            'fn go(cb) -> Int / {} = { let _: fn() -> Int / {} = cb; cb() }\n'
            'fn take(h) = ()\n'
            'let _ = take(go)\n',
            encoding="utf-8",
        )
        r_o3 = run([str(keel), str(d14c / "r8_3_ctx_take.skeg")], cwd=d14c)
        check("13o-3. contextual-only fn finalized for take(go) in Phase 2 (Astra R8 #3)", r_o3.returncode == 0, f"{r_o3.returncode} {r_o3.stdout!r} {r_o3.stderr!r}")

        (d14c / "r8_4_if_unreach.skeg").write_text(
            'if true { await async.scope { _ => () } } else { panic("x"); .Ok(()) }\n',
            encoding="utf-8",
        )
        r_o4a = run([str(keel), str(d14c / "r8_4_if_unreach.skeg")], cwd=d14c)
        check("13o-4a. unreachable .Ok(()) in if does not hint async.scope (Astra R8 #4)", r_o4a.returncode == 0, f"{r_o4a.returncode} {r_o4a.stdout!r} {r_o4a.stderr!r}")

        (d14c / "r8_4_match_unreach.skeg").write_text(
            'match 0 { 0 => await async.scope { _ => () }, _ => { panic("x"); .Ok(()) } }\n',
            encoding="utf-8",
        )
        r_o4b = run([str(keel), str(d14c / "r8_4_match_unreach.skeg")], cwd=d14c)
        check("13o-4b. unreachable .Ok(()) in match does not hint async.scope (Astra R8 #4)", r_o4b.returncode == 0, f"{r_o4b.returncode} {r_o4b.stdout!r} {r_o4b.stderr!r}")

        (d14c / "r8_5_branch_join.skeg").write_text(
            'fn run_send(cb: Sendable fn() -> Int / {}) -> Int / {} = cb()\n'
            'fn go(f) = f\n'
            'fn wrap(x, cb) = {\n'
            '  let _ = go(if true { cb } else { () => { let _ = x; 42 } })\n'
            '  run_send(cb)\n'
            '}\n'
            'let _ = wrap(MutList[Int].new(), () => 42)\n',
            encoding="utf-8",
        )
        r_o5 = run([str(keel), str(d14c / "r8_5_branch_join.skeg")], cwd=d14c)
        check("13o-5. branch join does not weaken cb Sendable (Astra R8 #5)", r_o5.returncode == 0, f"{r_o5.returncode} {r_o5.stdout!r} {r_o5.stderr!r}")

        (d14c / "r8_6_zero_later.skeg").write_text(
            'fn run_send(cb: Sendable fn() -> Int / {}) -> Int / {} = cb()\n'
            'fn fwd(cb) = run_send(cb)\n'
            'fn f() = {\n'
            '  let p = (0, later())\n'
            '  fwd(() => { let _ = p; 42 })\n'
            '}\n'
            'fn later() = 0\n'
            'let _ = f()\n',
            encoding="utf-8",
        )
        r_o6 = run([str(keel), str(d14c / "r8_6_zero_later.skeg")], cwd=d14c)
        check("13o-6. (0, later()) stays EBPending via has_pending_iv (Astra R8 #6)", r_o6.returncode == 0, f"{r_o6.returncode} {r_o6.stdout!r} {r_o6.stderr!r}")

        (d14c / "r8_7_err_hint.skeg").write_text(
            'fn fail[T]() -> Result[T, String] / {} = .Err("x")\n'
            'if false { await async.scope { _ => fail() } } else { let res = .Err("x"); res }\n',
            encoding="utf-8",
        )
        r_o7 = run([str(keel), str(d14c / "r8_7_err_hint.skeg")], cwd=d14c)
        check("13o-7. let res = .Err(\"x\"); res fits Result[Unit, String] hint (Astra R8 #7)", r_o7.returncode != 0 and r_o7.stderr.strip() == "x", f"{r_o7.returncode} {r_o7.stdout!r} {r_o7.stderr!r}")

        (d14c / "r8_8_local_fn_cap.skeg").write_text(
            'fn go(cb) = cb()\n'
            'fn f(plain: fn() -> Int / {}) = {\n'
            '  fn h() -> Int / {} = plain()\n'
            '  go(() => h())\n'
            '}\n'
            'let _ = f(() => 42)\n',
            encoding="utf-8",
        )
        r_o8 = run([str(keel), str(d14c / "r8_8_local_fn_cap.skeg")], cwd=d14c)
        check("13o-8. EBLocalFn capturing plain fn does not falsely upgrade Sendable (Astra R8 P2)", r_o8.returncode == 0, f"{r_o8.returncode} {r_o8.stdout!r} {r_o8.stderr!r}")

        # 13p. Astra Round 9 regressions
        (d14c / "r9_1_err_binding.skeg").write_text(
            'fn start() = wrap("error")\n'
            'fn log(msg) = { let _: String = msg; () }\n'
            'fn wrap(x) = {\n'
            '  let res = .Err(x)\n'
            '  match res { .Ok(_) => (), .Err(e) => log(e) }\n'
            '}\n'
            'start()\n',
            encoding="utf-8",
        )
        r_p1 = run([str(keel), str(d14c / "r9_1_err_binding.skeg")], cwd=d14c)
        check("13p-1. let res = .Err(x) preserves payload binding before wrap (Astra R9 #1)", r_p1.returncode == 0, f"{r_p1.returncode} {r_p1.stdout!r} {r_p1.stderr!r}")

        (d14c / "r9_2_eff_branch.skeg").write_text(
            'import package std module io\n'
            'fn run(f) = f()\n'
            'fn use_cb(cb) = {\n'
            '  let fallback: fn() -> Unit / {} = () => ()\n'
            '  run(if true { cb } else { fallback })\n'
            '}\n'
            'use_cb(() => { let _ = io.println("ok"); () })\n',
            encoding="utf-8",
        )
        r_p2 = run([str(keel), str(d14c / "r9_2_eff_branch.skeg")], cwd=d14c)
        check("13p-2. branch join preserves IO effect row for run param (Astra R9 #2)", r_p2.returncode == 0 and r_p2.stdout.strip() == "ok", f"{r_p2.returncode} {r_p2.stdout!r} {r_p2.stderr!r}")

        (d14c / "r9_3_list_local_fn.skeg").write_text(
            'fn run(p) = p[0]()\n'
            'fn main_ok() = {\n'
            '  fn helper() -> Int / {} = 42\n'
            '  run([() => helper()])\n'
            '}\n'
            'let _ = main_ok()\n',
            encoding="utf-8",
        )
        r_p3 = run([str(keel), str(d14c / "r9_3_list_local_fn.skeg")], cwd=d14c)
        check("13p-3. [() => helper()] resolves conservatively in Phase 2 (Astra R9 #3)", r_p3.returncode == 0, f"{r_p3.returncode} {r_p3.stdout!r} {r_p3.stderr!r}")

        # 14. Statement-level import in .skeg (Fix-B follow-up)
        d15 = tmp / "t15_stmt_imp"
        d15.mkdir()
        (d15 / "hlp.skeg").write_text('pub fn msg() = "stmt_ok"\n', encoding="utf-8")
        (d15 / "main.skeg").write_text('import package std module io\n{\n  import module hlp\n  io.println(hlp.msg())?\n}\n', encoding="utf-8")
        r_si = run([str(keel), str(d15 / "main.skeg")], cwd=d15)
        check("14. statement-level import module in .skeg", r_si.returncode == 0 and r_si.stdout.strip() == "stmt_ok", f"{r_si.returncode} {r_si.stdout!r} {r_si.stderr!r}")

    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    print(f"\n=== Skeg matrix: {passed} passed, {len(failed)} failed ===")
    return 0 if not failed else 1


if __name__ == "__main__":
    raise SystemExit(main())
