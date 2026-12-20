FROM docker.io/ocaml/opam:ubuntu-24.04-ocaml-5.4

USER root
RUN apt-get update && DEBIAN_FRONTEND=noninteractive apt-get install -y --no-install-recommends \
    clang python3 z3 nodejs git && rm -rf /var/lib/apt/lists/*

USER opam
WORKDIR /home/opam/lock
# Use the lock itself as the package manifest. There is no unlocked sibling.
COPY --chown=opam:opam bootstrap/archive/opam.locked ./keel-stage0.opam
RUN opam switch create keel-stage0 ocaml-base-compiler.5.4.1 --yes && \
    opam install --switch=keel-stage0 --yes --deps-only ./keel-stage0.opam

COPY --chown=opam:opam . /home/opam/keel
WORKDIR /home/opam/keel
RUN opam exec --switch=keel-stage0 -- ./bootstrap/archive/rebuild.sh
ENTRYPOINT ["/home/opam/keel/_build/default/bin/main.exe"]
