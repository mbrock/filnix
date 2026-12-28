# The C frontend and the standalone backend share the compiled
# Rocq libraries. The result also contains the compiler that
# the backend comparisons run on each test file.
{ pkgs }:
let
  inherit (pkgs) lib;
  inherit (lib) fileset;
  rocq = import ./rocq-packages.nix { inherit pkgs; };
  ocamlPackages = rocq.rocq-core.ocamlPackages;
  # Only the corpus check needs filcc. The model exports the same Rocq
  # objects under their Nanofil logical paths, including their imports.
  model =
    (import ./rocq.nix {
      inherit pkgs;
      filcc = null;
    }).model;
  backend = ../rocq/backend;
  names = map (lib.removeSuffix ".v") (
    lib.filter (lib.hasSuffix ".v") (
      lib.splitString "\n" (builtins.readFile (backend + "/_RocqProject"))
    )
  );
  imports = lib.genAttrs names (
    n: namespace:
    lib.unique (
      lib.concatMap
        (
          m:
          lib.filter (w: builtins.isString w && w != "") (
            builtins.split "[[:space:]]+" (builtins.elemAt m 2)
          )
        )
        (
          lib.filter builtins.isList (
            builtins.split
              "From[[:space:]]+${namespace}[[:space:]]+Require[[:space:]]+((Import|Export)[[:space:]]+)?([^.]*)\\."
              (builtins.readFile (backend + "/${n}.v"))
          )
        )
    )
  );
  theories = lib.genAttrs names (
    n:
    lib.unique (
      lib.concatMap (d: model.closure.${d} ++ [ d ]) (imports.${n} "Nanofil")
      ++ lib.concatMap (d: theories.${d}) (imports.${n} "Backend")
    )
  );
  link = ds: deps: ''
    mkdir -p backend/extraction theories "$out"
    ${lib.concatStrings (
      lib.mapAttrsToList (dir: ns: ''
        mkdir -p theories/${dir}
        ln -s -t theories/${dir} ${
          lib.concatMapStringsSep " " (d: "${model.vo.${d}}/${d}.vo") ns
        }
      '') (lib.groupBy (d: dirOf model.path.${d}) ds)
    )}
    cd backend
    sort -u /dev/null ${
      lib.concatMapStringsSep " " (d: "${vo.${d}}/closure") deps
    } > "$out/closure"
    xargs -r ln -s -t . < "$out/closure"
  '';
  # Keep only direct Backend edges in the derivation graph. Each object
  # lists its transitive imports so Rocq can load them without putting
  # hundreds of store paths in every build script.
  vo = lib.genAttrs names (
    n:
    pkgs.runCommand "nanofil-backend-${n}"
      {
        nativeBuildInputs = [
          rocq.rocq-cli
          rocq.stdlib
        ];
      }
      (
        link theories.${n} (imports.${n} "Backend")
        + ''
          cp ${backend + "/${n}.v"} ${n}.v
          start=$(date +%s%N)
          rocq compile -R ../theories Nanofil -R . Backend ${n}.v
          ms=$((($(date +%s%N) - start) / 1000000))
          printf '@@nanofil-backend %4d.%01ds %5d lines %s\n' \
            $((ms / 1000)) $((ms % 1000 / 100)) "$(wc -l <${n}.v)" ${n}.v > "$out/time"
          mv ${n}.vo ${n}.glob "$out/"
          echo "$out/${n}.vo" >> "$out/closure"
          ${lib.optionalString (n == "Extract") ''mv extraction "$out/"''}
        ''
      )
  );
  # Predict the Makefile's closed.sh batches so Nix can check them in
  # parallel and reuse them across edits. Make still requests the actual
  # batches below. A different invocation runs the check there instead.
  makeLines = lib.splitString "\n" (
    lib.replaceStrings [ "\\\n" ] [ " " ] (
      builtins.readFile ../rocq/backend/Makefile
    )
  );
  batches =
    group:
    let
      prefix = "${group} = ";
      line = lib.findFirst (lib.hasPrefix prefix) "" makeLines;
      modules = lib.filter (s: s != "") (
        lib.splitString " " (lib.removePrefix prefix line)
      );
      size = if group == "CHECKS" then 1 else 12;
    in
    lib.genList (i: lib.sublist (i * size) size modules) (
      lib.div (lib.length modules + size - 1) size
    );
  flags = "-R ../theories Nanofil -R . Backend";
  closed =
    batch:
    pkgs.runCommand "nanofil-backend-closed-${builtins.head batch}"
      {
        nativeBuildInputs = [
          rocq.rocq-cli
          rocq.stdlib
        ];
      }
      (
        link (lib.unique (lib.concatMap (n: theories.${n}) batch)) batch
        + ''
          ${lib.concatMapStrings (n: "cp ${backend + "/${n}.v"} ${n}.v\n") batch}
          sh ${../rocq/backend/closed.sh} '${toString batch}' ${flags}
          echo '${toString batch}' > "$out/checked"
        ''
      );
  checks = map closed (
    lib.concatMap batches [
      "REGS"
      "PIZLONATE"
      "CHECKS"
      "AMD64"
    ]
  );
  # Make's all target uses only part of _RocqProject. Let its rocq dep
  # rules select exactly which objects to install, as in a local build.
  objects =
    lib.concatMapStrings (n: "object.${n}.vo := ${vo.${n}}\n") names
    + lib.concatMapStrings (
      d: "object.../theories/${model.path.${d}}.vo := ${model.vo.${d}}\n"
    ) (lib.unique (lib.concatMap (n: theories.${n}) names));
  compilerSrc = fileset.toSource {
    root = ../.;
    fileset =
      fileset.difference
        (fileset.unions [
          ../rocq/theories
          ../rocq/backend
        ])
        (
          fileset.unions [
            ../rocq/theories/logic
            ../rocq/backend/tests
            ../rocq/backend/crane
          ]
        );
  };
in
pkgs.runCommandCC "nanofil-backend-build"
  {
    nativeBuildInputs = [
      rocq.rocq-cli
      rocq.stdlib
      ocamlPackages.ocaml
      ocamlPackages.findlib
    ];
    buildInputs = [ ocamlPackages.zarith ];
    inherit objects;
    passAsFile = [ "objects" ];
  }
  ''
    set -o pipefail
    cp -r ${compilerSrc} nanofil
    chmod -R u+w nanofil
    cp ${vo.Extract}/extraction/* nanofil/rocq/backend/extraction/
    export checked="$TMPDIR/checked"
    cat /dev/null ${
      lib.concatMapStringsSep " " (c: "${c}/checked") checks
    } > "$checked"
    mv nanofil/rocq/backend/closed.sh "$TMPDIR/closed.sh"
    cat > nanofil/rocq/backend/closed.sh <<'EOF'
    if [ "$#" = 7 ] && [ "$2 $3 $4 $5 $6 $7" = '${flags}' ] && grep -Fxq -- "$1" "$checked"; then
      exit 0
    fi
    exec sh "$TMPDIR/closed.sh" "$@"
    EOF
    cat >> "$objectsPath" <<'EOF'
    %.vo: %.v
    ${"\t"}@cp $(object.$@)/$(@F) $(object.$@)/$(*F).glob $(@D)/
    ${"\t"}@if test -f $(object.$@)/time; then cat $(object.$@)/time; fi
    EOF
    make -C nanofil/rocq/backend -f Makefile -f "$objectsPath" -j"$NIX_BUILD_CORES" all | tee timings.log
    mv "$TMPDIR/closed.sh" nanofil/rocq/backend/closed.sh
    mkdir -p $out/bin $out/tree
    cp nanofil/rocq/backend/nanofil-backend $out/bin/
    cp -r nanofil/rocq $out/tree/rocq
    cp timings.log $out/
  ''
