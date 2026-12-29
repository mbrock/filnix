# Count allocation exclusions and decoded allocated instructions on the -O gate.
# nix build -L --impure --no-link --print-out-paths -f nanofil/tests/gimso-coverage.nix
# The output is a text report. Append `corpus` to build just the corpus terms.
# Append `counter` to run the checker locally on five directories of terms:
# GIMSO_CACHE=$HOME/.gimso-cache "$counter" "$corpus" "$hello" "$zlib" "$lua" "$sqlite"
# Use a private directory for the trusted OCaml results. The checker reuses
# them only when its executable and the module input match byte for byte.
let
  flake = builtins.getFlake ("git+file://" + toString ../..);
  checks = flake.checks.x86_64-linux;
  gate = checks.nanofil-rocq-gate;
  backend = checks.nanofil-backend.backendBuild;
  pkgs = import flake.inputs.nixpkgs { system = "x86_64-linux"; };
  # Keep exactly the terms gate.sh submitted, including duplicate modules.
  corpus = gate.parts.corpus.overrideAttrs (old: {
    buildCommand =
      builtins.replaceStrings
        [ "patchShebangs" ]
        [
          ''
            export COVERAGE_DIR=$out
            sed -i '/^  "\$model" --module/i\  id=$(echo "$f" | sha256sum | cut -d" " -f1)\n  cp "$terms" "$COVERAGE_DIR/$id.terms" || exit 1\n  echo "$f" > "$COVERAGE_DIR/$id.source"' rocq/scripts/gate.sh
            patchShebangs''
        ]
        old.buildCommand;
  });
  sets = [
    "corpus"
    "hello"
    "zlib"
    "lua"
    "sqlite"
  ];
  terms = gate.packages // {
    inherit corpus;
  };
  verdicts = gate.parts // {
    inherit corpus;
  };
  counter =
    pkgs.runCommandCC "gimso-counter"
      {
        inherit (backend) nativeBuildInputs buildInputs;
      }
      ''
        tree=${backend}/tree/rocq
        mkdir extraction
        sed '/^Set Extraction Output Directory/,$d' "$tree/backend/Extract.v" > Coverage.v
        cat ${./gimso-coverage.v.in} >> Coverage.v
        rocq compile -R "$tree/theories" Nanofil -R "$tree/backend" Backend Coverage.v
        cd extraction
        mv nanofil_backend.ml original.ml
        ${pkgs.python3}/bin/python3 ${./gimso-cache.py} < original.ml > nanofil_backend.ml
        sed '/^let report =/,$d' "$tree/backend/extraction/main.ml" > count.ml
        echo 'let provider_file = "${./gimso-coverage.providers}"' >> count.ml
        cat ${./gimso-coverage.ml} >> count.ml
        ocamlfind ocamlopt -w -a -package zarith,unix -linkpkg nanofil_backend.mli nanofil_backend.ml count.ml -o $out
      '';
in
pkgs.runCommand "gimso-coverage" { passthru = { inherit corpus counter; }; }
  ''
    set -o pipefail
    set --
    ${pkgs.lib.concatMapStringsSep "\n" (name: ''
      expected=$(awk '$2 == "valid" {print $3}' ${verdicts.${name}}/summary)
      actual=$(find ${terms.${name}} -name '*.terms' | wc -l)
      echo "${name}: $actual captured, $expected valid"
      test "$actual" = "$expected"
      set -- "$@" ${terms.${name}}
    '') sets}
    # Keep the watcher's timestamps and the counter's diagnostics out of the report.
    ${pkgs.python3}/bin/python3 ${./watch.py} --label gimso-coverage --warn-after 900 --timeout 7200 -- \
      bash -c 'exec "$@" > "$out"' _ ${counter} "$@"
    cat "$out"
  ''
