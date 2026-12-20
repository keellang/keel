# Stage 0 oracle

Keep the archived OCaml compiler in a separate checkout. From the current
Keel repository, fetch the archive tag and start with a clean build context.

```sh
git fetch origin tag v0.7-ocaml-archive
git worktree add --detach ../keel-stage0 v0.7-ocaml-archive
cd ../keel-stage0
```

## Docker or Podman

```sh
engine=docker  # or podman
"$engine" build -f bootstrap/archive/Dockerfile -t keel-stage0 .
"$engine" run --rm keel-stage0 --file test/fixtures/e2e_v03.keel
```

The image runs `rebuild.sh` during the build and uses the verified oracle as
its entry point. The lock pins OCaml 5.4.1, Dune 3.25.0 and the compiler's
base packages. The Ubuntu image tag and system packages can change.

## Local opam

Start with initialized opam 2, Bash, clang, Python 3, Z3, Node.js and Git.
Keel needs no external OCaml runtime libraries. Give the standalone lock an
`.opam` filename so opam installs its exact dependencies directly.

```sh
opam switch create keel-stage0 ocaml-base-compiler.5.4.1 --yes
lockdir=$(mktemp -d)
cp bootstrap/archive/opam.locked "$lockdir/keel-stage0.opam"
opam install --switch=keel-stage0 --deps-only --yes "$lockdir/keel-stage0.opam"
rm "$lockdir/keel-stage0.opam" && rmdir "$lockdir"
opam exec --switch=keel-stage0 -- ./bootstrap/archive/rebuild.sh
```

The script checks tool versions, builds `@all`, checks the assembled Stage 1
source and replays the corpus with `_build/default/bin/main.exe`.

## Replay after M6

Return to the **current** checkout. With the bootstrapped compiler installed,
replay the retained observations without OCaml or the archive image.

```sh
cd -
python3 tests/differential/export_corpus.py --verify --keel target/bootstrap/keel
```

See the [corpus format and comparison rules](../../tests/differential/README.md).
