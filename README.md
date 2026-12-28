<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg" />
    <img src="assets/logo.svg" alt="Keel Enso Mon Logo" height="88" />
  </picture>
  &nbsp;&nbsp;&nbsp;&nbsp;
  <img src="assets/mascot.png" alt="Keel Albatross Mascot" height="88" />
</p>

# Keel v1.4.0

**Keel** is a GC-first, statically typed, immutable-by-default programming language built around **five strictly orthogonal axes**, backed by a **zero-OCaml self-hosted compiler (`keelc`)** targeting Native (LLVM, ABI v2 + 128-bit SIMD), WebAssembly, and experimental JVM (JDK 21 / Android API 34) / .NET CLR (.NET 10/11 CoreCLR) backends, a bundled standard library (`std`), and **64 machine-checked Rocq/Iris/CompCert/VST formal proofs** (`Admitted = 0`).

> **Post-`v1.4.0` progress on `main` (`3f4b244`, PRs `#63`–`#148` — unreleased):** Waves 6.1–10 4-target perf optimizations (Wave 10 `01–17` GM: Windows Native `0.950× C`, Linux Native `0.919× C`, WASM `0.778×–0.866×` Node V8, opt-in `KEEL_GC_POLICY=arena` + `INV-062` Phase 1b `scoped fn` stack arena), Wave 11 modern `std` (`std.{str,fmt,math,rand,time,codec,algo,url}`), Wave 12 ergonomics (`std.{optics,lazy}`, List/Map comprehensions, `#[cfg(...)]` / `--cfg`, `#[derive(Eq, Hashable, Show, Lenses)]`), and Wave 13 pure-Keel `packages/` (`keel_crypto`, `keel_json`, `keel_toml`, `keel_csv`, `keel_regex`). See [CHANGELOG.md](CHANGELOG.md) and [docs/roadmap.md](docs/roadmap.md).

- **Website & Live Playground:** [keellang.github.io](https://keellang.github.io) (powered by [keellang/keel-playground](https://github.com/keellang/keel-playground))
- **Benchmarks (11 workloads × 3 OSes):** [keellang/keel-benchmarks](https://github.com/keellang/keel-benchmarks)
- **License:** MIT + NO CLAUDE License (MITNC-1.0, `LicenseRef-MITNC-1.0`) — see [LICENSE](LICENSE) and [CHANGELOG.md](CHANGELOG.md)

## Five Orthogonal Axes

1. **Data & Scope**: Anonymous fixed-arity tuples, nominal immutable `record`/`enum`, restricted shared mutable `class` (`/ Mut`), and unified second-class `scoped` handles (`scoped mut T` builders, `scoped ByteSlice`, `scoped MutexGuard`, `scoped fn`).
2. **Capabilities**: Linear two-predicate chain `Data ⊂ Sendable ⊂ Any Type`.
3. **Effects & Control**: Single effect system (`/ {IO, Async, Mut, e}`), explicit `await`, `Result`/`Option`/`?`, LIFO `defer`, `panic`/`recover`, `use <-`, `|>`, and `Bounce[T]` / `trampoline`.
4. **Abstraction**: Package-internal inference with explicit `pub` contracts, contextual `opaque` nominal types (`[pub|internal] opaque record|class|enum`), generics `[T]`, nominal `interface` + explicit `witness` (`using:`), lexical `import extension`, and lexical `unsafe`.
5. **Execution & Meta**: Bounded CTFE `const` (`10,000` steps / `64` frames) and a single-lowering Semantic Verified SSA IR (`pub opaque enum Verified`) targeting Native (LLVM), WebAssembly, JVM, and CLR.

Under `/ IO`, `io.*` builtins provide strict UTF-8 / binary file I/O, framed stdio, environment, directory, metadata, shell-free subprocesses, and `defer`-backed advisory file locks. Non-blocking async networking and monotonic timers live under `net.*` (`/ {IO, Async}`, backed by `kqueue` on macOS/BSD, `epoll` on Linux, and native `IOCP` on Windows). Projects opt into the compiler-bundled standard library via `std = { builtin = "std" }` in `keel.toml` (`std.{io,fs,cli,env,process,path,test,net,http,simd,str,fmt,math,rand,time,codec,algo,url,optics,lazy}`).

## Ecosystem Repositories (Single Responsibility)

This repository ships **only** the **Keel Core language, self-hosted compiler (`keelc` / `keel_compiler`), runtime, formal proofs, and bundled `std`**. The package manager, developer tools, libraries, and companion projects live in dedicated repositories:

- [keellang/tidal](https://github.com/keellang/tidal) — Official Cargo-style package manager, project driver, and plugin runner (`tidal`)
- [keellang/keel-fmt](https://github.com/keellang/keel-fmt) — Official source formatter (`tidal fmt` / `keel-fmt`)
- [keellang/keel-lsp](https://github.com/keellang/keel-lsp) — Official Language Server (`tidal lsp` / `keel-lsp`)
- [keellang/keel-lint](https://github.com/keellang/keel-lint) — Official linter (`tidal lint` / `keel-lint`)
- [keellang/keel-crypto](https://github.com/keellang/keel-crypto) — Pure-Keel cryptographic primitives (`ct_eq`, SHA-256, HMAC-SHA256, PBKDF2-HMAC-SHA256, BLAKE2b)
- [keellang/keel-json](https://github.com/keellang/keel-json) — Strict RFC 8259 JSON parser, DOM, JSON Pointer, and deterministic serializer
- [keellang/keel-toml](https://github.com/keellang/keel-toml) — TOML 1.0 parser, typed `TomlValue`, and canonical serializer
- [keellang/keel-csv](https://github.com/keellang/keel-csv) — RFC 4180 CSV/TSV parser & writer with header-keyed records
- [keellang/keel-regex](https://github.com/keellang/keel-regex) — Pure `/ {}` linear-time `O(N × M)` ReDoS-free Thompson NFA + lockstep PikeVM regex engine
- [keellang/keel-playground](https://github.com/keellang/keel-playground) — Self-hosted `wasm32-wasip1` Browser Playground
- [keellang/keel-vscode](https://github.com/keellang/keel-vscode) — VS Code / Cursor / Open VSX extension (`keel-lsp`, `keel-fmt`, native debugger)
- [keellang/keel-web](https://github.com/keellang/keel-web) — Pure-Keel web framework (JSON, router, middleware, `scope`/`resources`, live & test servers)
- [keellang/keel-contract](https://github.com/keellang/keel-contract) — Pure-Keel interface contract & Z3-backed `opaque` invariant verifier
- [keellang/keel-ssg](https://github.com/keellang/keel-ssg) — Pure-Keel static page generator powering [keellang.github.io](https://keellang.github.io)
- [keellang/keel-benchmarks](https://github.com/keellang/keel-benchmarks) — Cross-language 11-benchmark × 3-OS suite (CPU/SIMD, GC, JSON, concurrent, I/O, async)
- OS package managers: [keellang/homebrew-tap](https://github.com/keellang/homebrew-tap) (macOS arm64 & Linux x86_64), [keellang/scoop-bucket](https://github.com/keellang/scoop-bucket) (Windows x64), [keellang/keel-aur](https://github.com/keellang/keel-aur) (Arch Linux AUR)

## Install

Prebuilt v1.4.0 archives with `SHA256SUMS.txt` are published on [GitHub Releases](https://github.com/keellang/keel/releases/tag/v1.4.0), or install via a package manager:

- **Homebrew (macOS Apple Silicon & Linux x86_64):**
  ```sh
  brew install keellang/tap/keel
  ```
- **Scoop (Windows x64):**
  ```powershell
  scoop bucket add keellang https://github.com/keellang/scoop-bucket
  scoop install keellang/keel
  ```
- **Arch Linux (AUR):** packaging files live in [keellang/keel-aur](https://github.com/keellang/keel-aur).
- **Cargo-style plugin installation from source:**
  ```sh
  keel install --git https://github.com/keellang/keel-fmt --tag v1.0.0
  keel install --git https://github.com/keellang/keel-lsp --tag v1.0.0
  keel install --git https://github.com/keellang/keel-lint --tag v1.0.0
  keel --list
  ```

## Authoritative Docs

- [docs/spec.md](docs/spec.md) — Keel v1.2 5-Axis Core language specification.
- [docs/roadmap.md](docs/roadmap.md) — release history, self-hosted compiler layers, and post-1.0 milestones.
- [docs/invariants.md](docs/invariants.md) — compiler layers, complexity budgets, and guards (`INV-001`–`INV-090`).
- [docs/adr/0001-native-abi-v2.md](docs/adr/0001-native-abi-v2.md) — Native ABI v2 (inline bump-pointer nursery & unboxed numeric arrays).
- [proofs/TCB.md](proofs/TCB.md) — verification boundary for all 64 audited theorems (`FV-1`–`FV-4`, `cabi_check`).
- [compiler/keel.toml](compiler/keel.toml) — self-hosted compiler manifest (`1.4.0`).

## Build & Test

Run from the repository root on x86-64 Linux, arm64 macOS, or x86-64 Windows. Bootstrap requires Python 3 (with LZMA) and Clang. For the full test suite, install Git, Node.js, Z3, and (on POSIX) `nm`. On Windows use `target/bootstrap/keel.exe`.

```sh
python3 bootstrap/bootstrap.py --out target/bootstrap/keel
KEEL_REQUIRE_Z3=1 python3 scripts/test_self_hosted.py --keel target/bootstrap/keel
```

### Package, Parallel Build & Plugin Workflow

```sh
tidal new my_app && cd my_app
tidal check
tidal test -j 4
tidal build --release -j 4
tidal run -- --arg1
tidal fmt --check
tidal lint --strict-sigs
tidal --list
```

`tidal` ([keellang/tidal](https://github.com/keellang/tidal)) provides the full Cargo-style workflow (`new`/`init`, `pkg set/info`, `add`/`remove`/`lock`/`fetch`/`update`/`deps`/`metadata`, `override`, `cache gc`, `check`/`build`/`run`/`test`, `install`/`uninstall`/`--list`, `release-check`, and external plugin dispatch) and invokes `keelc` via the `keel.resolved_graph.v1` JSON contract (`--resolved-graph PATH` / `KEELC_RESOLVED_GRAPH`). `keelc` itself can also be invoked directly for single-file and local project compilation (`keelc check`, `keelc build`, `keelc run`, `keelc test`, `--emit-*`, `--dump-*`).

## Formal Verification

```sh
./proofs/setup_env.sh
opam exec --switch=keel-fv -- make -C proofs verify
```

Verifies all **64 audited top-level theorems** (`Admitted = 0`, `coqchk`, `Print Assumptions`, `clightgen` sync, and `FV-4` oracle differential checks) in the `keel-fv` opam switch (Rocq 9.1.1, Iris 4.5.0, CompCert 3.17, VST 3.2beta).
