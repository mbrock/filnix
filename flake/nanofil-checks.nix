# This file assembles all nanofil compiler, Rocq, backend, λANF, SFI, and
# real-program checks for a target Linux system while sharing a single
# evaluation of the Rocq theory graph.
{
  pkgs,
  filcc-staging,
  pkgsFilcStaging,
  nanofil-sfi,
}:
let
  nanofilRocq = import ../nanofil/nix/rocq.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofilGlibc = import ../nanofil/nix/glibc.nix {
    inherit pkgs;
    filcc = filcc-staging;
    model = nanofilRocq.model;
  };
in
{
  nanofil = import ../nanofil/nix/check.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-smoke = import ../nanofil/nix/check.nix {
    inherit pkgs;
    filcc = filcc-staging;
    smoke = true;
  };
  nanofil-rocq = nanofilRocq;
  nanofil-docs = import ../nanofil/nix/docs.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-rocq-parse = nanofilRocq.parse;
  # The extracted validator on every -O module of the corpus,
  # hello, zlib, Lua and SQLite (.github/workflows/nanofil-gate.yml).
  nanofil-rocq-gate = import ../nanofil/nix/rocq-gate.nix {
    inherit pkgs;
    filcc = filcc-staging;
    driver = nanofilRocq.model.driver;
  };
  nanofil-rocq-full = import ../nanofil/nix/rocq.nix {
    inherit pkgs;
    filcc = filcc-staging;
    full = true;
  };
  nanofil-logic-spikes = import ../nanofil/nix/spikes.nix {
    inherit pkgs;
    filcc = filcc-staging;
    model = nanofilRocq.model;
  };
  # Programs linked with nanofil's IR of user glibc, proved
  # (nanofil/docs/glibc-ir.md); off the main path.
  nanofil-glibc = nanofilGlibc;
  # Every glibc proof file that does not need the interpreter's
  # runtime compiles against an abstract one twice daily.
  nanofil-glibc-abstract = nanofilGlibc.abstractGeneral;
  nanofil-backend = import ../nanofil/nix/backend.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-frontend = import ../nanofil/nix/frontend.nix {
    inherit pkgs;
  };
  nanofil-backend-full = import ../nanofil/nix/backend.nix {
    inherit pkgs;
    filcc = filcc-staging;
    full = true;
  };
  # The same backend extracted to C++ by Crane.
  nanofil-backend-crane = import ../nanofil/nix/backend-crane.nix {
    inherit pkgs;
  };
  # Proof-certified SFI soundness proofs and extracted ELF64 verifier
  # (nanofil/docs/sfi.md) on nanofil's pinned Rocq 9.3.0.
  inherit nanofil-sfi;
  # λANF through AnfLower.v against ocamlopt (nanofil/docs/lambda-anf.md,
  # M2). Opt-in; runs only when named.
  nanofil-anf-lower = import ../nanofil/nix/anf-lower.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  # The Gallina backend itself through λANF, against its OCaml build (M3).
  nanofil-anf-backend = import ../nanofil/nix/anf-backend.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  # The Gallina C frontend through λANF, against its OCaml build.
  nanofil-anf-frontend = import ../nanofil/nix/anf-frontend.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  # That backend as libnanofil.so, called in one process (M4).
  nanofil-anf-lib = import ../nanofil/nix/anf-lib.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-hello = import ../nanofil/nix/hello.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-hello-glibc = import ../nanofil/nix/hello-glibc.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  # Hello's checked objects for the glibc image generator.
  nanofil-hello-fixture = import ../nanofil/nix/hello-fixture.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-zlib = import ../nanofil/nix/zlib.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-lua = import ../nanofil/nix/lua.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-bzip2 = import ../nanofil/nix/bzip2.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-lz4 = import ../nanofil/nix/lz4.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-sqlite = import ../nanofil/nix/sqlite.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-sed = import ../nanofil/nix/sed.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-jq = import ../nanofil/nix/jq.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-dash = import ../nanofil/nix/dash.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-xz = import ../nanofil/nix/xz.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-make = import ../nanofil/nix/make.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-coreutils = import ../nanofil/nix/coreutils.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-bash = import ../nanofil/nix/bash.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  nanofil-swipl = import ../nanofil/nix/swipl.nix {
    inherit pkgs;
    filcc = filcc-staging;
    pkgsFilc = pkgsFilcStaging;
  };
  inherit
    (import ../nanofil/nix/python.nix {
      inherit pkgs;
      filcc = filcc-staging;
    })
    nanofil-python
    nanofil-python-regrtest-plain
    ;
}
