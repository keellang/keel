#!/usr/bin/env python3
"""Dynamic host CPU (and optional RAM) concurrency budget helper (100% CPU on CI, 80% locally)."""

import argparse
import ctypes
import os
import subprocess
import sys


DEFAULT_CAP_RATIO = 0.8


def _cgroup_cpu_limit():
    try:
        with open("/sys/fs/cgroup/cpu.max", "r", encoding="utf-8") as f:
            parts = f.read().strip().split()
            if len(parts) == 2 and parts[0] != "max":
                quota, period = int(parts[0]), int(parts[1])
                if quota > 0 and period > 0:
                    return max(1, quota // period)
    except (OSError, ValueError):
        pass
    try:
        with open("/sys/fs/cgroup/cpu/cpu.cfs_quota_us", "r", encoding="utf-8") as fq:
            quota = int(fq.read().strip())
        with open("/sys/fs/cgroup/cpu/cpu.cfs_period_us", "r", encoding="utf-8") as fp:
            period = int(fp.read().strip())
        if quota > 0 and period > 0:
            return max(1, quota // period)
    except (OSError, ValueError):
        pass
    return None


def _cgroup_mem_bytes():
    for path in ("/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory/memory.limit_in_bytes"):
        try:
            with open(path, "r", encoding="utf-8") as f:
                raw = f.read().strip()
                if raw != "max":
                    val = int(raw)
                    # Ignore bogus near-2^63 "unlimited" cgroup v1 sentinels.
                    if 0 < val < (1 << 50):
                        return val
        except (OSError, ValueError):
            pass
    return None


def host_cpu_count():
    """Return effective CPU count available to this process (respecting affinity and cgroups)."""
    cpus = os.cpu_count() or 1
    if hasattr(os, "sched_getaffinity"):
        try:
            aff = len(os.sched_getaffinity(0))
            if aff > 0:
                cpus = min(cpus, aff)
        except OSError:
            pass
    cg = _cgroup_cpu_limit()
    if cg is not None:
        cpus = min(cpus, cg)
    return max(1, cpus)


def host_mem_gb():
    """Return effective host RAM in GiB (respecting Linux cgroups), or None if unavailable."""
    total_bytes = None
    if os.name == "nt":
        try:
            class _MemStatusEx(ctypes.Structure):
                _fields_ = [
                    ("dwLength", ctypes.c_ulong),
                    ("dwMemoryLoad", ctypes.c_ulong),
                    ("ullTotalPhys", ctypes.c_ulonglong),
                    ("ullAvailPhys", ctypes.c_ulonglong),
                    ("ullTotalPageFile", ctypes.c_ulonglong),
                    ("ullAvailPageFile", ctypes.c_ulonglong),
                    ("ullTotalVirtual", ctypes.c_ulonglong),
                    ("ullAvailVirtual", ctypes.c_ulonglong),
                    ("ullAvailExtendedVirtual", ctypes.c_ulonglong),
                ]
            st = _MemStatusEx()
            st.dwLength = ctypes.sizeof(_MemStatusEx)
            if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(st)):
                total_bytes = int(st.ullTotalPhys)
        except (AttributeError, OSError):
            pass
    elif sys.platform == "darwin":
        try:
            out = subprocess.check_output(["sysctl", "-n", "hw.memsize"], text=True, encoding="utf-8", timeout=5)
            total_bytes = int(out.strip())
        except (OSError, ValueError, subprocess.SubprocessError):
            pass
    else:
        try:
            with open("/proc/meminfo", "r", encoding="utf-8") as f:
                for line in f:
                    if line.startswith("MemTotal:"):
                        total_bytes = int(line.split()[1]) * 1024
                        break
        except (OSError, ValueError):
            pass
        cg = _cgroup_mem_bytes()
        if cg is not None:
            total_bytes = cg if total_bytes is None else min(total_bytes, cg)
    if total_bytes is None or total_bytes <= 0:
        return None
    return total_bytes / (1024.0 ** 3)


def max_jobs(cap_ratio=None, mem_gb_per_job=None):
    """Return max allowed worker count (100% CPU on GitHub Actions CI when default, 80% locally and for RAM)."""
    if cap_ratio is None:
        cpu_ratio = 1.0 if os.environ.get("GITHUB_ACTIONS", "").lower() == "true" else DEFAULT_CAP_RATIO
        mem_ratio = DEFAULT_CAP_RATIO
    else:
        if not (0.0 < cap_ratio <= 1.0):
            raise ValueError(f"cap_ratio must be in (0, 1], got {cap_ratio}")
        cpu_ratio = cap_ratio
        mem_ratio = cap_ratio
    cap = max(1, int(host_cpu_count() * cpu_ratio))
    if mem_gb_per_job is not None:
        if mem_gb_per_job <= 0:
            raise ValueError(f"mem_gb_per_job must be > 0, got {mem_gb_per_job}")
        mem = host_mem_gb()
        if mem is not None:
            mem_cap = max(1, int((mem * mem_ratio) / mem_gb_per_job))
            cap = min(cap, mem_cap)
    return cap


def resolve_jobs(requested=None, cap_ratio=None, mem_gb_per_job=None):
    """Resolve worker count, dynamically clamping to the host CPU (and optional RAM) cap."""
    cap = max_jobs(cap_ratio=cap_ratio, mem_gb_per_job=mem_gb_per_job)
    if requested is None:
        return cap
    if requested < 1:
        raise ValueError(f"jobs must be >= 1, got {requested}")
    return min(requested, cap)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cap-ratio", type=float, default=None)
    ap.add_argument("--requested", "-j", type=int, default=None)
    ap.add_argument("--mem-gb-per-job", type=float, default=None)
    args = ap.parse_args()
    try:
        print(resolve_jobs(args.requested, args.cap_ratio, args.mem_gb_per_job))
    except ValueError as err:
        sys.exit(f"host_jobs error: {err}")


if __name__ == "__main__":
    main()
