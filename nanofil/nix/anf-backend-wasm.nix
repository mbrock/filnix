# This derivation builds the verified Gallina compiler backend as a
# standalone WebAssembly 32-bit module (`$out/backend.wasm`).
#
# It compiles `AnfBackend.Drive.run` (`anf/backend/Drive.v`) through
# CertiRocq's `-O 3` pipeline (`certirocq-anf.nix`, `Tap.v`), lowers the
# λANF through `SfiWasm.v` (`anf-lower --wasm`), and validates the module
# with `wasm-validate --enable-tail-call`. The browser playground
# (`nanofil/web/play/`) loads this module alongside `anf_wasm_rt.mjs` to
# run the verified register-allocating backend directly in WebAssembly.
{ pkgs }:
let
  certirocq = import ./certirocq-anf.nix { inherit pkgs; };
  inherit (certirocq) rocq ocamlPackages;
  inherit (pkgs.lib) fileset;
  # Only the executable compiler modules imported by Drive.v, Tap.v and
  # anf-lower belong in this fileset, so proof-only edits under
  # rocq/backend/ or rocq/theories/ do not invalidate backend.wasm.
  coreFiles = map (f: ../rocq/theories/core/${f}.v) [
    "Cfg"
    "IRNotation"
    "Ieee"
    "IndexedEvidence"
    "Maps"
    "Memory"
    "Ops"
    "Run"
    "Runtime"
    "Semantics"
    "Syntax"
    "Term"
    "Transport"
    "ValidFast"
    "Validate"
    "Values"
  ];
  backendFiles = map (f: ../rocq/backend/${f}.v) [
    "Abi"
    "Amd64Machine"
    "Amd64Memory"
    "Amd64Step"
    "Amd64Word"
    "Asm"
    "CheckGuard"
    "CheckHoist"
    "CheckRenew"
    "CheckReuse"
    "Checks"
    "Compile"
    "Copy"
    "Elf"
    "Emit"
    "EmitData"
    "EmitInst"
    "EmitModule"
    "EmitObject"
    "EmitOps"
    "EmitThunk"
    "Encode"
    "Escape"
    "FrameSlots"
    "FreshChecks"
    "Fuse"
    "HalfCheck"
    "IrTerm"
    "IrText"
    "Layout"
    "Liveness"
    "Nfb"
    "NfbTerm"
    "Order"
    "Pizlonate"
    "Plan"
    "PlanTerm"
    "Promote"
    "Regs"
    "Schedule"
    "TermCfg"
    "Text"
  ];
  src = fileset.toSource {
    root = ../.;
    fileset =
      fileset.difference
        (fileset.unions (
          [
            ../anf/lower
            ../anf/rx
            ../anf/backend/Drive.v
            ../anf/backend/Tap.v
          ]
          ++ coreFiles
          ++ backendFiles
        ))
        (
          fileset.unions [
            ../anf/lower/tests
            ../anf/lower/native
            ../anf/lower/sfi_door
            ../anf/lower/wasm
            ../anf/lower/shell.nix
            ../anf/lower/README.md
          ]
        );
  };
in
pkgs.runCommandCC "nanofil-anf-backend-wasm"
  {
    passthru = { inherit certirocq; };
    nativeBuildInputs = [
      rocq.rocq-core
      ocamlPackages.ocaml
      ocamlPackages.findlib
      pkgs.wabt
    ];
    buildInputs = [
      certirocq
      rocq.stdlib
      ocamlPackages.zarith
    ];
  }
  ''
    set -euo pipefail
    cp -r ${src} nanofil
    chmod -R u+w nanofil
    cd nanofil

    # Keep rocq/backend/Makefile and _RocqProject out of src: they change on
    # every new proof module, while this build only needs the compiler files.
    printf '%s\n' \
      'FLAGS = -R ../theories Nanofil -R . Backend' \
      'SOURCES = $(wildcard *.v)' \
      'MODEL = $(wildcard ../theories/core/*.v)' \
      '.deps: $(SOURCES) $(MODEL)' \
      $'\trocq dep $(FLAGS) $(MODEL) $(SOURCES) >$@ 2>/dev/null' \
      '%.vo: %.v' \
      $'\trocq compile $(FLAGS) $<' \
      '-include .deps' \
      > rocq/backend/Makefile

    export ROCQPATH=${certirocq}/lib/coq/9.3/user-contrib:${rocq.stdlib}/lib/coq/9.3/user-contrib''${COQPATH:+:$COQPATH}''${ROCQPATH:+:$ROCQPATH}
    unset COQPATH
    export OCAMLPATH=${certirocq}/lib/ocaml/${ocamlPackages.ocaml.version}/site-lib''${OCAMLPATH:+:$OCAMLPATH}
    export CAML_LD_LIBRARY_PATH=${certirocq}/lib/ocaml/${ocamlPackages.ocaml.version}/site-lib/stublibs''${CAML_LD_LIBRARY_PATH:+:$CAML_LD_LIBRARY_PATH}

    make -C rocq/backend -j"$NIX_BUILD_CORES" \
      Compile.vo Layout.vo Asm.vo IrText.vo NfbTerm.vo Encode.vo Elf.vo ../theories/core/Maps.vo
    make -C anf/lower -j"$NIX_BUILD_CORES" anf-lower

    mkdir -p work
    cp anf/lower/Prims.v anf/rx/Rx.v anf/backend/Drive.v anf/backend/Tap.v work/
    flags=(-w -all -R "$PWD/rocq/theories" Nanofil -R "$PWD/rocq/backend" Backend -R . AnfBackend)
    (
      cd work
      rocq compile "''${flags[@]}" Prims.v
      rocq compile "''${flags[@]}" Rx.v
      rocq compile "''${flags[@]}" Drive.v
      rocq compile "''${flags[@]}" Tap.v
    )

    mkdir -p "$out"
    anf/lower/anf-lower --wasm work/AnfBackend.Drive.run.ir "$out/backend.wasm"
    wasm-validate --enable-tail-call "$out/backend.wasm"
  ''
