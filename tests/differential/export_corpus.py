#!/usr/bin/env python3
"""Export Stage 0 observations or replay the retained differential corpus."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from host_jobs import resolve_jobs  # noqa: E402
DEFAULT = Path(__file__).resolve().with_name("corpus.json")
FIXTURES = ROOT / "test/fixtures"
PROGRAMS = {
    "five_axes": """record Box(n: Int)
enum Item { Full(x: Box), Empty }
class Acc(mut n: Int)
fn get[T: Data](x: T) -> T = x
fn main() -> Int / Mut {
  let a = Acc(1)
  let item = Item.Full(get(Box(41)))
  a.n = a.n + match item { .Full(x) => x.n, .Empty => 0 }
  a.n
}""",
    "async": """fn main() -> Int / Async {
  let ch = Channel[Int].new()
  let task = await async.spawn { await ch.send(37) }
  let result = await ch.recv()
  ignore(await task.join())
  match result { .Some(n) => n, .None => -1 }
}""",
    "scoped": """fn main() -> Int {
  let b = Bytes.build { out =>
    use s <- "xyz".bytes().with_slice(1..<3)
    out.push_slice(s)
  }
  b.byte_at(1)
}""",
    "float": "fn main() -> Float = (1.25 + 0.5) * 2.0",
    "utf8": """fn main() -> Bool = "a雪".runes()[1] == '雪' && "雪".bytes().len == 3""",
    "recover": """fn main() -> String = match recover { panic("caught") } {
  .Err(f) => f.primary, .Ok(_) => "unexpected"
}""",
    "defer": """fn main() -> Int / IO {
  defer { trace("outer") }
  defer { trace("inner") }
  7
}""",
    "ctfe": """fn square(n: Int) -> Int = n * n
const ANSWER: Int = square(6) + 6
fn main() -> Int = ANSWER""",
    "trampoline": """fn step(n: Int) -> Bounce[Int] =
  if n == 0 { .Done(42) } else { .More(() => step(n - 1)) }
fn main() -> Int = trampoline(step(10000))""",
    "int_overflow": """fn main() -> String = match recover { 9223372036854775807 + 1 } {
  .Err(f) => f.primary, .Ok(_) => "unexpected"
}""",
}

# Require the intended checker error even during regeneration.
INVALID = {
    "effect": ("E_EFFECT", 'pub fn f() -> Unit / {} { trace("oops") }'),
    "capture": ("E_CAPTURE", """pub fn f() -> Int / {} {
  let mut x = 0
  fn bump() -> Int { x = x + 1; x }
  bump()
}"""),
    "type": ("E_TYPE", "fn main() -> Int = true"),
    "law1_escape": ("E_SCOPED_ESCAPE", "fn leak(b: scoped mut Bytes) -> Bytes = b"),
    "law1_storage": ("E_SCOPED", "record Bad(s: ByteSlice)"),
    "law2_exclusive": ("E_EXCLUSIVITY", """fn two(a: scoped mut Bytes, b: scoped mut Bytes) -> Unit {
  a.push_byte(1)
  b.push_byte(2)
}
fn main() -> Bytes = Bytes.build { buf => two(buf, buf) }"""),
    "law3_suspend": ("E_SCOPED_ASYNC", """pub fn bad(ch: Channel[Int], cb: scoped fn(Int) -> Unit) -> Unit / Async {
  await ch.send(2)
  cb(1)
}"""),
    "sendable": ("E_CAPABILITY", """class Counter(mut n: Int)
pub fn bad(m: Mutex[Counter]) -> Unit / {} { ignore(m) }"""),
    "public_effect": ("E_PUB_EFFECT", "pub fn missing() -> Int = 1"),
    "redundant_await": ("E_REDUNDANT_AWAIT", "pub fn bad() -> Int / Async { await 42 }"),
    "missing_await": ("E_MISSING_AWAIT", "pub fn bad(ch: Channel[Int]) -> Unit / Async { ch.send(1) }"),
    "parse": ("E_PARSE", "fn main( -> Int = 1"),
    "non_exhaustive": ("E_EXHAUSTIVE", """enum Color { Red, Green, Blue }
pub fn bad(c: Color) -> Int / {} = match c { .Red => 1, .Green => 2 }"""),
    "unbound": ("E_UNBOUND", "fn main() -> Int = not_defined"),
    "immutable": ("E_MUT", "fn main() -> Int { let n = 0; n = 1; n }"),
    "key_type": ("E_KEY_TYPE", "pub fn bad(s: Set[Float]) -> Int / {} = s.len"),
    "arithmetic": ("E_TYPE", "fn main() -> Int = 1 + false"),
}
FIXTURE_NAMES = ("e2e_v03", "dogfood_v03")


def digest(data):
    return hashlib.blake2b(data, digest_size=32).hexdigest()


def golden(data):
    if len(data) != 827:
        raise ValueError("expected 827-byte KMI1")
    return dict(hex=data.hex(), blake2b_256=digest(data), bytes=len(data))


def invoke(binary, *args):
    return subprocess.run([binary, *args], capture_output=True, text=True, encoding="utf-8",
                          timeout=180, cwd=ROOT)


def output(binary, *args):
    result = invoke(binary, *args)
    if result.returncode:
        raise ValueError(f"{args[0]}: {result.stderr.strip()}")
    return result.stdout


def evaluate(binary, path, self_hosted):
    return invoke(binary, *(["--run-eval"] if self_hosted else []), "--file", path)


def ir_expectations(binary, path, self_hosted):
    ir = output(binary, "--dump-ir", "--file", path)
    if not ir.strip():
        raise ValueError("empty IR")
    validation = dict(ok=True, digest=digest(ir.encode()))
    if self_hosted:
        reply = json.loads(output(binary, "--validate-ir", "--file", path))
        if reply != validation:
            raise ValueError(f"IR validation mismatch: {reply}")
    llvm = path.with_suffix(".ll")
    output(binary, "--emit-llvm", llvm, "--file", path)
    # ABI v1 KeelFnDesc fields end in parameter slots, slot_count, entry_pc.
    rows = re.findall(r"%KeelFnDesc \{ ptr [^,]+, ptr @keel_fn_(\d+), i32 \d+, ptr [^,]+, i32 (\d+), i32 \d+ \}",
                      llvm.read_text(encoding="utf-8"))
    if not rows or [int(i) for i, _ in rows] != list(range(len(rows))):
        raise ValueError("missing or unordered function descriptors")
    return dict(slot_counts=[int(n) for _, n in rows], ir_validation=validation)


def export(binary, work):
    kmi = golden(bytes.fromhex((FIXTURES / "golden_kmi_v1.hex").read_text(encoding="utf-8")))
    kmi["fixtures"] = {}
    positive, negative = [], []
    programs = {name: (FIXTURES / (name + ".keel")).read_text(encoding="utf-8")
                for name in FIXTURE_NAMES}
    programs.update(PROGRAMS)
    for name, source in programs.items():
        path = work / (name + ".keel")
        path.write_bytes(source.encode())
        result = evaluate(binary, path, False)
        if result.returncode or not result.stdout:
            raise ValueError(f"{name}: {result.stderr}")
        positive.append(dict(name=name, source=source, stdout=result.stdout, exit=result.returncode))
        if name in FIXTURE_NAMES:
            kmi["fixtures"][name] = ir_expectations(binary, path, False)
    for name, (code, source) in INVALID.items():
        path = work / (name + ".keel")
        path.write_bytes(source.encode())
        result = evaluate(binary, path, False)
        if result.returncode != 1 or not result.stderr.startswith(code + ":"):
            raise ValueError(f"{name}: expected {code}, got {result.stderr}")
        negative.append(dict(name=name, source=source, code=code, exit=result.returncode))
    return dict(schema_version=1, canonical_eval=positive, negative_diagnostics=negative, kmi_golden=kmi)


def _verify_case(binary, case, work, self_hosted, kmi):
    name = case["name"]
    path = work / (name + ".keel")
    path.write_bytes(case["source"].encode())
    result = evaluate(binary, path, self_hosted)
    local_failures = {}
    if name in INVALID:
        matches = result.stderr.startswith(case["code"] + ":") and case["code"] == INVALID[name][0]
    else:
        matches = result.stdout == case["stdout"]
    if result.returncode != case["exit"] or not matches:
        local_failures[name] = dict(exit=result.returncode, stdout=result.stdout, stderr=result.stderr)
    if name in FIXTURE_NAMES:
        try:
            actual = ir_expectations(binary, path, self_hosted)
            if actual != kmi["fixtures"][name]:
                local_failures[name + "_ir"] = actual
        except ValueError as error:
            local_failures[name + "_ir"] = str(error)
    return local_failures


def _verify_kmi(binary, work, self_hosted, kmi):
    try:
        if self_hosted:
            path = work / "golden.hex"
            path.write_bytes((kmi["hex"] + "\n").encode())
            encoded = output(binary, "--kmi-roundtrip", path)
        else:
            encoded = (FIXTURES / "golden_kmi_v1.hex").read_text(encoding="utf-8")
        if golden(bytes.fromhex(encoded)) != {k: v for k, v in kmi.items() if k != "fixtures"}:
            return {"kmi": "KMI bytes or BLAKE2b-256 mismatch"}
    except ValueError as error:
        return {"kmi": str(error)}
    return {}


def verify(binary, data, work, jobs=None):
    positives, negatives = data["canonical_eval"], data["negative_diagnostics"]
    kmi = data["kmi_golden"]
    if (data["schema_version"] != 1 or [c["name"] for c in positives] != [*FIXTURE_NAMES, *PROGRAMS]
            or [c["name"] for c in negatives] != list(INVALID)
            or set(kmi["fixtures"]) != set(FIXTURE_NAMES)):
        raise ValueError("invalid or incomplete v1 corpus")
    probe = work / "probe.keel"
    probe.write_bytes(b"fn main() -> Int = 0")
    # Stage 0 defaults to eval and rejects the explicit self-hosted flag.
    self_hosted = "unknown option '--run-eval'" not in evaluate(binary, probe, True).stderr
    cases = positives + negatives
    workers = resolve_jobs(jobs)
    failures = {}
    if workers <= 1:
        for case in cases:
            failures.update(_verify_case(binary, case, work, self_hosted, kmi))
        failures.update(_verify_kmi(binary, work, self_hosted, kmi))
    else:
        with ThreadPoolExecutor(max_workers=min(workers, len(cases) + 1)) as pool:
            futs = [pool.submit(_verify_case, binary, case, work, self_hosted, kmi) for case in cases]
            futs.append(pool.submit(_verify_kmi, binary, work, self_hosted, kmi))
            for fut in futs:
                failures.update(fut.result())
    total = len(positives) + len(negatives) + len(FIXTURE_NAMES) + 1
    print(json.dumps(dict(total=total, passed=total - len(failures), failed=len(failures),
                          failures=failures), sort_keys=True))
    return int(bool(failures))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--export", action="store_true")
    mode.add_argument("--verify", action="store_true")
    parser.add_argument("--oracle", "--keel", dest="binary", type=Path, required=True)
    parser.add_argument("--out", type=Path, default=DEFAULT)
    parser.add_argument("--corpus", type=Path, default=DEFAULT)
    parser.add_argument("-j", "--jobs", type=int, default=None,
                        help="Max parallel workers (capped at 80%% of host CPUs)")
    args = parser.parse_args()
    binary = args.binary.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        os.environ.update(KEEL_HOME=tmp, KEEL_STD_DIR=str(ROOT / "std"), KEEL_RUNTIME_DIR=str(ROOT / "runtime/native"))
        if args.export:
            data = export(binary, work)
            args.out.write_bytes((json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode())
            return 0
        return verify(binary, json.loads(args.corpus.read_bytes()), work, jobs=args.jobs)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as error:
        print(json.dumps(dict(error=str(error))))
        sys.exit(1)
