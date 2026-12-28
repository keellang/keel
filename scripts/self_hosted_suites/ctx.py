"""Shared environment, CPU-permit scheduler, and platform helpers for self-hosted suites."""
import argparse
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
import traceback
import urllib.parse

REPO = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(REPO, "scripts"))
from host_jobs import resolve_jobs  # noqa: E402

_TLS = threading.local()
_PRINT_LOCK = threading.Lock()
_MAX_WORKERS = 1
_KEEL_TEST_JOBS = 1
_BOOT_SHARD_JOBS = 1
_CPU_COND = threading.Condition()
_CPU_FREE = 1
_CPU_MULTI_WAITERS = 0
_STRESS_SEM = None


def _init_scheduler(workers, multi_suite=False, has_bootstrap=False):
    global _MAX_WORKERS, _KEEL_TEST_JOBS, _BOOT_SHARD_JOBS, _CPU_FREE, _CPU_MULTI_WAITERS, _STRESS_SEM
    _MAX_WORKERS = max(1, workers)
    _CPU_FREE = _MAX_WORKERS
    _CPU_MULTI_WAITERS = 0
    if multi_suite and has_bootstrap and _MAX_WORKERS > 1:
        # Partition budget cleanly only when bootstrap_fixed_point runs concurrently with keel test.
        _KEEL_TEST_JOBS = max(1, _MAX_WORKERS // 2)
        _BOOT_SHARD_JOBS = max(1, _MAX_WORKERS - _KEEL_TEST_JOBS)
    else:
        _KEEL_TEST_JOBS = _MAX_WORKERS
        _BOOT_SHARD_JOBS = _MAX_WORKERS
    if _MAX_WORKERS > 1:
        # Bound concurrent KEEL_GC_STRESS=1 sessions (1 on 4-core CI, 2 on 16-core local).
        stress_cap = max(1, min(2, _MAX_WORKERS // 2))
        _STRESS_SEM = threading.BoundedSemaphore(stress_cap)
    else:
        _STRESS_SEM = None


def run_with_permits(fn, stress=False, cpu_permits=1):
    """Acquire shared host-wide CPU (and optional stress) permits in fixed order."""
    global _CPU_FREE, _CPU_MULTI_WAITERS
    if getattr(_TLS, "holding_permit", False):
        raise RuntimeError("nested run_with_permits detected: parent must not hold scheduler permits across nested work")
    need = max(1, min(int(cpu_permits), _MAX_WORKERS))
    s_sem = _STRESS_SEM if stress else None
    if s_sem is not None:
        s_sem.acquire()
    try:
        if _MAX_WORKERS > 1:
            with _CPU_COND:
                if need > 1:
                    _CPU_MULTI_WAITERS += 1
                    try:
                        while _CPU_FREE < need:
                            _CPU_COND.wait()
                    finally:
                        _CPU_MULTI_WAITERS -= 1
                        if _CPU_MULTI_WAITERS == 0 and _CPU_FREE > 0:
                            _CPU_COND.notify_all()
                else:
                    while _CPU_FREE < 1 or _CPU_MULTI_WAITERS > 0:
                        _CPU_COND.wait()
                _CPU_FREE -= need
        _TLS.holding_permit = True
        try:
            return fn()
        finally:
            _TLS.holding_permit = False
            if _MAX_WORKERS > 1:
                with _CPU_COND:
                    _CPU_FREE += need
                    _CPU_COND.notify_all()
    finally:
        if s_sem is not None:
            s_sem.release()


def parallel_call(fns):
    """Run independent callables concurrently under the global 80%-CPU permit scheduler."""
    fns = list(fns)
    if not fns:
        return []
    if _MAX_WORKERS <= 1 or len(fns) == 1:
        return [fn() for fn in fns]
    parent_kh = getattr(_TLS, "keel_home", None)

    def _wrapped(fn):
        prev_kh = getattr(_TLS, "keel_home", None)
        _TLS.keel_home = parent_kh
        try:
            return fn()
        finally:
            _TLS.keel_home = prev_kh

    with ThreadPoolExecutor(max_workers=min(len(fns), _MAX_WORKERS)) as pool:
        futs = [pool.submit(_wrapped, fn) for fn in fns]
        return [fut.result() for fut in futs]
IS_WIN = os.name == "nt"
EXE_EXT = ".exe" if IS_WIN else ""
OBJ_EXT = ".obj" if IS_WIN else ".o"
LINK_LIBS = ["-lws2_32"] if IS_WIN else ["-lm", "-lpthread"]
THREAD_LIBS = [] if IS_WIN else ["-lpthread"]

COMPILER_LAYER_ALLOWLIST = {
    "support": {"support"},
    "syntax": {"support", "syntax"},
    "pkg": {"support", "syntax", "pkg"},
    "check": {"support", "syntax", "pkg", "check"},
    "ir": {"support", "syntax", "check", "ir"},
    "eval": {"support", "ir", "eval"},
    "wasm": {"support", "ir", "wasm"},
    "llvm": {"support", "ir", "llvm"},
    "jvm": {"support", "ir", "jvm"},
    "clr": {"support", "ir", "clr"},
    "build": {"support", "pkg", "check", "ir", "llvm", "build"},
    "cli": {"support", "syntax", "pkg", "check", "ir", "eval", "wasm", "llvm", "jvm", "clr", "build", "cli"},
}

RETIRED_V02_TOKENS = [
    "ReadSync",
    "FreezeSync",
    "~Escapable",
    "dependsOn",
    "scoped once",
    "BytePool",
    "HashBuilder",
    "let!",
    "do!",
    "return!",
    "let rec",
]

FROZEN_KEEL_RT_H_BLAKE256 = "49132a8cad280fb09e7fe524ab9aec57a745017345578f0d227dad523bb4b2de"

GC_CORE_SYMBOLS = sorted([
    "keel_gc_core_checked_align8",
    "keel_gc_core_nursery_alloc",
    "keel_gc_core_write_barrier",
    "keel_gc_core_forward_slot",
    "keel_gc_core_rewrite_fat_handle",
    "keel_gc_core_cheney_next",
    "keel_gc_core_mark_slot",
    "keel_gc_core_sweep_step",
    "keel_gc_core_poison_nursery",
])

ALLOWED_PRIVATE_KEEL_RT = {
    "keel_rt_create",
    "keel_rt_destroy",
    "keel_rt_run_entry",
    "keel_rt_run_entry_args",
}


def file_uri(path):
    return pathlib.Path(path).resolve().as_uri()


def toml_escape_path(path):
    return path.replace("\\", "/")


def make_env(extra=None):
    env = dict(os.environ)
    env["KEEL_STD_DIR"] = os.path.join(REPO, "std")
    env["KEEL_RUNTIME_DIR"] = os.path.join(REPO, "runtime", "native")
    keel_home = getattr(_TLS, "keel_home", None)
    if keel_home:
        env["KEEL_HOME"] = keel_home
        env.pop("KEEL_BUILD_CACHE", None)
    # Prevent each keel subprocess from spawning up to 8 internal clang workers on top of our
    # host-wide 80%-CPU scheduler (which caused 80+ concurrent clang processes and 4-5x L3 thrash).
    if _MAX_WORKERS > 1:
        env["KEEL_JOBS"] = "1"
    for key in ("KEEL_Z3", "KEEL_Z3_BIN"):
        val = env.get(key, "").strip()
        if val:
            env[key] = os.path.abspath(val)
    for k in ("KEEL_GC_STRESS", "KEEL_GC_SHADOW_CHECK", "KEEL_RT_JSON", "KEEL_RT_PROFILE"):
        env.pop(k, None)
    if extra:
        env.update(extra)
    # Under KEEL_GC_STRESS=1 every allocation triggers a minor GC that poisons the entire nursery
    # with 0xDE. Using a 64 KiB nursery (instead of Wave 2's 8 MiB default) keeps 100% identical
    # per-allocation evacuation/poisoning coverage while avoiding 128x redundant DRAM memset.
    if env.get("KEEL_GC_STRESS") == "1" and not (extra and "KEEL_GC_NURSERY_BYTES" in extra):
        env["KEEL_GC_NURSERY_BYTES"] = "65536"
    return env


def run_cmd(args, cwd=REPO, env=None, stdin_bytes=None, check=True, timeout=300, stress=False, cpu_permits=1):
    kw = {"input": stdin_bytes} if stdin_bytes is not None else {"stdin": subprocess.DEVNULL}
    run_env = env if env is not None else make_env()
    is_stress = stress or run_env.get("KEEL_GC_STRESS") == "1"
    res = run_with_permits(
        lambda: subprocess.run(
            args,
            cwd=cwd,
            env=run_env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=timeout,
            **kw,
        ),
        stress=is_stress,
        cpu_permits=cpu_permits,
    )
    if check and res.returncode != 0:
        raise AssertionError(
            f"command failed (exit {res.returncode}): {' '.join(args)}\n"
            f"stdout:\n{res.stdout.decode('utf-8', 'replace')}\n"
            f"stderr:\n{res.stderr.decode('utf-8', 'replace')}"
        )
    return res


def write_file(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def get_keel_test_jobs():
    return _KEEL_TEST_JOBS


def get_boot_shard_jobs():
    return _BOOT_SHARD_JOBS


_ABSDIFF_OK_SRC = """fn gt_span(a: Int, b: Int) -> Int / Mut {
  if a > b {
    a - b
  } else {
    b - a
  }
}

fn ge_span(a: Int, b: Int) -> Int / Mut {
  if a >= b {
    a - b
  } else {
    b - a
  }
}

fn lt_span(a: Int, b: Int) -> Int / Mut {
  if a < b {
    b - a
  } else {
    a - b
  }
}

fn le_span(a: Int, b: Int) -> Int / Mut {
  if a <= b {
    b - a
  } else {
    a - b
  }
}

fn multi_sel(a: Int, b: Int) -> (Int, Int) / Mut {
  let mut tag = 0
  let d = if a >= b {
    tag = 10
    a - b
  } else {
    tag = 20
    b - a
  }
  (d, tag)
}

fn pure_diamond(xs: List[Int], ys: List[Int]) -> Int / {} {
  let mut i = 0
  let mut acc = 0
  while i < xs.len {
    let av = xs[i]
    let bv = ys[i]
    if av > bv {
      acc = acc.wrapping_add(av - bv)
    } else {
      acc = acc.wrapping_add(bv - av)
    }
    i = i + 1
  }
  acc
}

fn k_cond(a: MutList[Int], b: MutList[Int], n: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < n {
    let av = a[i]
    let bv = b[i]
    if av > bv {
      acc = acc.wrapping_add(av - bv)
    } else {
      acc = acc.wrapping_add(bv - av)
    }
    i = i + 1
  }
  acc
}

fn main() -> String / Mut {
  let imin = -9223372036854775807 - 1
  let imax = 9223372036854775807
  let r1 = match recover { gt_span(0, imin) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let r2 = match recover { gt_span(imin, 0) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let r3 = match recover { gt_span(imax, imin) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let r4 = match recover { lt_span(imin, 0) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let r5 = match recover { lt_span(0, imin) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let r6 = match recover { ge_span(0, imin) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let r7 = match recover { le_span(0, imin) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let m1 = multi_sel(-1, imin)
  let m2 = multi_sel(imin, -1)
  let m3 = multi_sel(5, 5)
  let z1 = gt_span(imin, imin)
  let z2 = ge_span(imax, imax)
  let z3 = lt_span(-1, imin)
  let z4 = le_span(imin, -1)
  let pd = pure_diamond([10, 2, imin, -1], [3, 9, imin, imin])
  let a = MutList[Int].new(); a.push(10); a.push(2); a.push(imin); a.push(-1)
  let b = MutList[Int].new(); b.push(3); b.push(9); b.push(imin); b.push(imin)
  let lc = k_cond(a, b, 4)
  let ba = MutList[Int].new(); ba.push(0)
  let bb = MutList[Int].new(); bb.push(imin)
  let ltrap = match recover { k_cond(ba, bb, 1) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  let ltrap2 = match recover { k_cond(bb, ba, 1) } { .Err(f) => f.primary, .Ok(v) => "ok:${v}" }
  "${r1}|${r2}|${r3}|${r4}|${r5}|${r6}|${r7}|${m1.0}:${m1.1}|${m2.0}:${m2.1}|${m3.0}:${m3.1}|${z1},${z2},${z3},${z4}|${pd}|${lc}|${ltrap}|${ltrap2}"
}
"""

_ABSDIFF_WANT_OK = (
    'value: "integer overflow|integer overflow|integer overflow|integer overflow|'
    'integer overflow|integer overflow|integer overflow|9223372036854775807:10|'
    '9223372036854775807:20|0:10|0,0,9223372036854775807,9223372036854775807|'
    '-9223372036854775795|-9223372036854775795|integer overflow|integer overflow"\n'
    'trace: []'
)

_ABSDIFF_SPAN_BASE = """fn gt_s(a: Int, b: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < 1 {
    if a > b {
      acc = acc.wrapping_add(a - b)
    } else {
      acc = acc.wrapping_add(b - a)
    }
    i = i + 1
  }
  acc
}
fn lt_s(a: Int, b: Int) -> Int / Mut {
  let mut i = 0
  let mut acc = 0
  while i < 1 {
    if a < b {
      acc = acc.wrapping_add(b - a)
    } else {
      acc = acc.wrapping_add(a - b)
    }
    i = i + 1
  }
  acc
}
"""

_ABSDIFF_SPAN_CASES = (
    ("gt_then", "gt_s(0, -9223372036854775807 - 1)", 6),
    ("gt_else", "gt_s(-9223372036854775807 - 1, 0)", 8),
    ("lt_then", "lt_s(-9223372036854775807 - 1, 0)", 19),
    ("lt_else", "lt_s(0, -9223372036854775807 - 1)", 21),
)
