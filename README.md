<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg" />
    <img src="assets/logo.svg" alt="Keel Enso Mon Logo" height="88" />
  </picture>
  &nbsp;&nbsp;&nbsp;&nbsp;
  <img src="assets/mascot.png" alt="Keel Albatross Mascot" height="88" />
</p>

# Keel v1.0.0

**Keel** is a GC-first, statically typed, immutable-by-default programming language built around **five strictly orthogonal axes**, backed by a **zero-OCaml self-hosted compiler** targeting Native (LLVM) and WebAssembly, a bundled standard library (`std` 1.0.0), and **58 machine-checked Rocq/Iris/CompCert/VST formal proofs** (`Admitted = 0`).

- **Website & Live Playground:** [keellang.github.io](https://keellang.github.io) (compiled locally in-browser via self-hosted `wasm32-wasip1`)
- **Benchmarks (7 workloads × 3 OSes):** [keellang/keel-benchmarks](https://github.com/keellang/keel-benchmarks)
- **License:** MIT — see [LICENSE](LICENSE) and [CHANGELOG.md](CHANGELOG.md)

## Five Orthogonal Axes

1. **Data & Scope**: Anonymous fixed-arity tuples, nominal immutable `record`/`enum`, restricted shared mutable `class` (`/ Mut`), and unified second-class `scoped` handles (`scoped mut T` builders, `scoped ByteSlice`, `scoped MutexGuard`, `scoped fn`).
2. **Capabilities**: Linear two-predicate chain `Data ⊂ Sendable ⊂ Any Type`.
3. **Effects & Control**: Single effect system (`/ {IO, Async, Mut, e}`), explicit `await`, `Result`/`Option`/`?`, LIFO `defer`, `panic`/`recover`, `use <-`, `|>`, and `Bounce[T]` / `trampoline`.
4. **Abstraction**: Package-internal inference with explicit `pub` contracts, contextual `opaque` nominal types (`[pub|internal] opaque record|class|enum`), generics `[T]`, nominal `interface` + explicit `witness` (`using:`), lexical `import extension`, and lexical `unsafe`.
5. **Execution & Meta**: Bounded CTFE `const` (`10,000` steps / `64` frames) and a single-lowering Semantic Verified SSA IR (`pub opaque enum Verified`) targeting Native (LLVM) and WebAssembly.

Scientific notation, raw UTF-8 strings, auto-dedented triple quotes, and binary literals work in constants and ordinary expressions (`b"\x00\xFF".len == 2`, `"bytes=${b"KL".len}" == "bytes=2"`). Interpolation uses the prelude `Show` interface.

Under `/ IO`, `io.*` builtins provide strict UTF-8 / binary file I/O, framed stdio, environment, directory, metadata, shell-free subprocesses, and `defer`-backed advisory file locks returning canonical `Result` tags. Strictly separated from blocking I/O, non-blocking async networking and monotonic timers live under `net.*` (`/ {IO, Async}`, backed by `kqueue` on macOS/BSD, `epoll` on Linux, and native `IOCP` on Windows). Projects opt into the compiler-bundled standard library via `std = { builtin = "std" }` in `keel.toml` and access `std.io`, `std.fs`, `std.cli`, `std.env`, `std.process`, `std.path`, `std.test`, `std.net`, and `std.http` via `import package std`.

## Ecosystem Repositories

This repository ships the **Keel Core language, self-hosted compiler, runtime, formal proofs, browser Playground, and bundled `std`**. Companion libraries and tooling live in dedicated repositories:

- [keellang/keel-web](https://github.com/keellang/keel-web) — Pure-Keel web framework (JSON, router, middleware, `scope`/`resources`, in-memory & live server, `examples/web_api`)
- [keellang/keel-contract](https://github.com/keellang/keel-contract) — Pure-Keel interface contract & Z3-backed `opaque` invariant verifier (`keel.api.v1` / `keel.ir.v1`)
- [keellang/keel-ssg](https://github.com/keellang/keel-ssg) — Pure-Keel static page generator powering [keellang.github.io](https://keellang.github.io)
- [keellang/keel-vscode](https://github.com/keellang/keel-vscode) — VS Code / Cursor / Open VSX TextMate grammar and `keel lsp` extension
- [keellang/keel-benchmarks](https://github.com/keellang/keel-benchmarks) — Cross-language 7-benchmark × 3-OS benchmark suite & interactive dashboard
- Package managers: [keellang/homebrew-tap](https://github.com/keellang/homebrew-tap) (macOS arm64 & Linux x86_64), [keellang/scoop-bucket](https://github.com/keellang/scoop-bucket) (Windows x64), [keellang/keel-aur](https://github.com/keellang/keel-aur) (Arch Linux AUR `keel-bin`)

## Install

Prebuilt v1.0.0 archives with `SHA256SUMS.txt` are published on [GitHub Releases](https://github.com/keellang/keel/releases/tag/v1.0.0), or install via a package manager:

- **Homebrew (macOS Apple Silicon & Linux x86_64):**
  ```sh
  brew install keellang/tap/keel
  ```
- **Scoop (Windows x64):**
  ```powershell
  scoop bucket add keellang https://github.com/keellang/scoop-bucket
  scoop install keellang/keel
  ```
- **Arch Linux (AUR `keel-bin`):** packaging files live in [keellang/keel-aur](https://github.com/keellang/keel-aur) (`PKGBUILD` + `.SRCINFO`).

## Authoritative Docs

- [docs/spec.md](docs/spec.md) — Keel v1.0 5-Axis Core language specification.
- [docs/roadmap.md](docs/roadmap.md) — release history, self-hosted compiler layers, and post-1.0 research backlog.
- [docs/invariants.md](docs/invariants.md) — compiler layers, complexity budgets, and guards (`INV-001`–`INV-057`).
- [proofs/TCB.md](proofs/TCB.md) — verification boundary for Core type soundness (`FV-1`), concurrency (`FV-2`), abstract generational GC (`FV-3a`), full deductive C11 GC core verification & refinement (`FV-3b`, all 9 functions of `keel_gc_core.c`), strict-C11 C ABI ingress verification (`cabi_check`, all 5 functions of `keel_cabi_check.c`), and the SSA validator + extracted oracle (`FV-4`).
- [compiler/keel.toml](compiler/keel.toml) — self-hosted compiler manifest (`1.0.0`).

## Build & Test

Run from the repository root on x86-64 Linux, arm64 macOS, or x86-64 Windows. Bootstrap requires Python 3 (with LZMA) and Clang. For the full test suite, install Git, Node.js, Z3, and (on POSIX) `nm`. On Windows use `target/bootstrap/keel.exe`.

```sh
python3 bootstrap/bootstrap.py --out target/bootstrap/keel
KEEL_REQUIRE_Z3=1 python3 scripts/test_self_hosted.py --keel target/bootstrap/keel
```

Bootstrap verifies the seed bundle, links the host LLVM seed with its runtime snapshot for Stage 1, then rebuilds from source with the live runtime for Stages 2 and 3, asserting byte-identical `stage2.ll == stage3.ll` before installing the compiler. Add `--require-no-ocaml` to reject `ocaml`, `dune`, or `opam` on `PATH`.

### Run, Inspect, and Compile

```sh
./target/bootstrap/keel --version
./target/bootstrap/keel -e 'fn main() = 6 * 7'
src=test/fixtures/e2e_v03.keel
./target/bootstrap/keel --opt --dump-ir --file "$src"
./target/bootstrap/keel --dump-ir-json --file "$src"
./target/bootstrap/keel --dump-api-json --file "$src"
./target/bootstrap/keel --verify-opt --run-native --file "$src"
./target/bootstrap/keel --dump-wat --file "$src"
./target/bootstrap/keel --run-wasm --file "$src"
./target/bootstrap/keel --emit-wasm e2e.wasm --file "$src"
node runtime/keel_wasm_host.mjs e2e.wasm
./target/bootstrap/keel --dump-llvm --file "$src"
./target/bootstrap/keel --emit-llvm e2e.ll --file "$src"
./target/bootstrap/keel --emit-native e2e -g --file "$src"
KEEL_RT_PROFILE=trace.json ./e2e
```

Release builds (`--release`) enable `-O2` and pure `/ {}` IR optimizations re-sealed by `Ir_validate.verify`; use `--verify-opt` for Z3 SMT-LIB2 translation validation and the experimental `--opt-egraph` for the opt-in acyclic e-graph pass (legacy flag mode). Native builds support DWARF 4 (`-g`), panic traces (`KEEL_RT_BACKTRACE=0|1`), and profiling (`KEEL_RT_PROFILE=<path|-|fd:N>`).

### Package & Library Workflow

```sh
keel new my_app && cd my_app
keel check
keel test
keel build --release
keel run -- --arg1
keel lsp
```

`keel` provides Cargo-style subcommands: `new`/`init`, `pkg set/info`, `add`/`remove`/`lock`/`fetch`/`update`/`deps`, `override add/remove/list/clear`, `cache gc`, `check`/`build`/`run`/`test`, opt-in `lint --strict-sigs [--fix] [--json]`, `release-check`, and `lsp`. Native builds cache per-module `.kmi`, `KSIG1`, and `.o` artifacts (`--build-cache PATH`, `KEEL_BUILD_CACHE`, read-only under `--frozen`). Library targets export monomorphic root `pub fn` declarations through the frozen `keel_cabi_v1` C11/C++17 ABI (`--emit-shared`, `--emit-static`, `--emit-header`, `--c-prefix`) or typed WebAssembly ABI v3 ES modules (`--emit-wasm-esm`).

### Browser Playground

The browser playground compiles source and REPL submissions locally using the self-hosted `wasm32-wasip1` compiler (`playground/keel_compiler.wasm` + zero-dependency WASI preview1 shim `playground/keel_compiler.js`) and executes emitted WASM in a Web Worker. Run `playground/build.sh` with a self-hosted `keel` binary and `wasi-sdk` (`WASI_SYSROOT` / `WASI_SDK_PATH`) to rebuild `playground/keel_compiler.wasm` and synchronize `playground/keel_wasm_host.mjs`.

## Formal Verification

```sh
./proofs/setup_env.sh
opam exec --switch=./proofs -- make -C proofs verify
```

Verifies all **58 audited top-level theorems** (`Admitted = 0`, `coqchk`, `Print Assumptions`, `clightgen` sync, and `FV-4` oracle differential checks) in an isolated `proofs/_opam` switch (Rocq 9.1.1, Iris 4.5.0, CompCert 3.17, VST 3.2beta).
