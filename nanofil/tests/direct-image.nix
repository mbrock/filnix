# nix build --max-jobs 6 --impure -f nanofil/tests/direct-image.nix --argstr rev "$(git rev-parse HEAD)" example
# Other reports: minigzip, hello, lua, luac. Set --arg cached false to
# compare the unmodified extraction. Reports are measurements, not proofs.
{
  rev,
  cached ? true,
}:
let
  flake = builtins.getFlake ("git+file://" + toString ../.. + "?rev=" + rev);
  pkgs = import flake.inputs.nixpkgs { system = "x86_64-linux"; };
  checks = flake.checks.x86_64-linux;
  backend = checks.nanofil-backend.backendBuild;
  cc = import (flake.outPath + "/nanofil/nix/nanofil-cc.nix") {
    inherit pkgs;
    filcc = flake.packages.x86_64-linux.filcc-staging;
    terms = true;
  };
  emit =
    pkgs.runCommandCC "image-allocated"
      {
        inherit (backend) nativeBuildInputs buildInputs;
      }
      ''
        bash ${./gimso-hello-emitter.sh} ${backend}/tree/rocq "$out"
      '';
  images =
    pkg: a: b:
    pkgs.runCommandCC "direct-${pkg}" { } ''
      set -eo pipefail
      mkdir -p $out/{bin,obj,asm}
      cd $out
      ln -s ${checks.nanofil-rocq-gate.packages.${pkg}} terms
      ln -s ${pkgs.binutils-unwrapped}/bin/as bin/as
      for f in terms/*.terms; do
        name=''${f#*-}
        obj=''${name%.terms}
        ${emit} <"$f" >asm/$obj.s
        bin/as -o obj/$obj asm/$obj.s
        echo "$obj" >>compiled
      done
      link() {
        grep -vx "$2.o" compiled | sed 's|^|obj/|' >inputs
        ${cc} @inputs -Wl,-Map,$1.map -lm -ldl -o bin/$1
      }
      link ${a} ${b}
      link ${b} ${a}
      ${
        if pkg == "zlib" then
          "bin/example >smoke; echo hello | bin/minigzip | bin/minigzip -d | grep hello"
        else
          "bin/lua -v; bin/luac -v"
      }
    '';
  driver =
    pkgs.runCommandCC "direct-checks"
      {
        inherit (backend) nativeBuildInputs buildInputs;
      }
      ''
        tree=${backend}/tree/rocq
        mkdir extraction
        sed '/^Set Extraction Output Directory/,$d' "$tree/backend/Extract.v" >Image.v
        cat ${./direct-image.v.in} >>Image.v
        rocq compile -R "$tree/theories" Nanofil -R "$tree/backend" Backend Image.v
        cd extraction
        ${pkgs.lib.optionalString cached ''
          mv nanofil_backend.ml original.ml
          ${pkgs.python3}/bin/python3 ${./gimso-cache.py} <original.ml >nanofil_backend.ml
        ''}
        sed '/^let report =/,$d' "$tree/backend/extraction/main.ml" >driver.ml
        cat ${./direct-image.ml} >>driver.ml
        ocamlfind ocamlopt -w -a -package zarith,unix -linkpkg nanofil_backend.mli nanofil_backend.ml driver.ml -o "$out"
      '';
  zlib = images "zlib" "example" "minigzip";
  lua = images "lua" "lua" "luac";
  report =
    root: program:
    pkgs.runCommand "direct-report-${program}"
      {
        nativeBuildInputs = [
          pkgs.python3
          pkgs.binutils
        ];
        passthru = { inherit root driver; };
      }
      ''
        set -eo pipefail
        mkdir -p $out/${program}
        dir=$out/${program}
        cp ${./hello-placement/observe.py} observe.py
        cp ${./hello-placement/ranges.py} ranges.py
        cp ${./hello_elf.py} hello_elf.py
        export PYTHONPATH=$PWD
        python3 observe.py ${root} $dir/objects $dir ${program}
        python3 ${./direct-image.py} ${root} $dir >$dir/table
        echo 'revision=${rev} cached=${builtins.toJSON cached} image=${root} tls_limit=1048576' >$out/report
        for check in build resolve place manifest provided select library getter inventory narrow flat; do
          python3 ${./watch.py} --label ${program}-$check --timeout 3600 -- \
            ${pkgs.time}/bin/time -f "cost $check %e %M" -o cost ${driver} ${root} "$dir" 1048576 "$check" | tee -a $out/report
          cat cost >>$out/report
        done
        # Keep the checks independent. A getter can pass selection and still
        # fail narrow when the caller copies an unpinned import.
        awk -v program=${program} '
          $1 == "file" && $2 == "build" { files++ }
          $1 == "file" && $2 != "select" && $2 != "manifest" && $4 != "pass" {
            if ($2 != "getter" && $2 != "flat") library[$3] = 1
            if ($2 != "library" && $2 != "flat") getter[$3] = 1
            if ($2 != "library" && $2 != "narrow") supplied[$3] = 1
          }
          $1 == "image" && $2 == "narrow" { l = files - length(library); g = files - length(getter) }
          END { print "summary", program, "files", files, "library", files-length(library),
                      "getter", files-length(getter), "before-narrow", l, g,
                      "DirectNoLocalsBuild.supplied-file-checks", files-length(supplied) }
        ' $out/report | tee -a $out/report
        # The report keeps each refusal. The cover counts a file only when
        # the proposed rules remove every blocker on its compiled route.
        python3 ${./direct-cover.py} $out/report >$out/cover
        # Zero cannot accommodate the first frame. The same image with the
        # original stack limit must accept the inventory in the zlib control.
        ${pkgs.lib.optionalString (program == "example") ''
          grep '^image inventory true ' $out/report
          ${driver} ${root} "$dir" 0 inventory >control
          grep '^image inventory false ' control
          grep '^file inventory adler32.o ' control | grep -v ' pass$'
        ''}
      '';
in
{
  inherit driver;
  example = report zlib "example";
  minigzip = report zlib "minigzip";
  hello = report (import ./gimso-hello-image.nix { inherit rev; }) "hello";
  lua = report lua "lua";
  luac = report lua "luac";
}
