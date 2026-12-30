# nix build --impure -f nanofil/tests/gimso-hello-image.nix --argstr rev "$(git rev-parse HEAD)"
# The gate's wrapper normally links objects from clang. Assemble the allocated
# listing of the checked term instead, keeping all three products together.
{ rev }:
let
  flake = builtins.getFlake ("git+file://" + toString ../.. + "?rev=" + rev);
  pkgs = import flake.inputs.nixpkgs { system = "x86_64-linux"; };
  backend = flake.checks.x86_64-linux.nanofil-backend.backendBuild;
  filcc = flake.packages.x86_64-linux.filcc-staging;
  cc = import (flake.outPath + "/nanofil/nix/nanofil-cc.nix") {
    inherit pkgs filcc;
    terms = true;
  };
  emit =
    pkgs.runCommandCC "hello-allocated"
      {
        inherit (backend) nativeBuildInputs buildInputs;
      }
      ''
        bash ${./gimso-hello-emitter.sh} ${backend}/tree/rocq "$out"
      '';
in
pkgs.runCommandCC "gimso-hello-image" { } ''
  set -eo pipefail
  mkdir -p $out/{bin,obj,terms,asm}
  tar -xf ${pkgs.hello.src} --strip-components=1
  CC=${filcc}/bin/clang ./configure --disable-nls >configure.log
  export NANOFIL_OPT=-O NANOFIL_LOG=$out/compiled NANOFIL_TERMS=$out/terms
  sed '/^mv .*NANOFIL_TERMS/,$d' ${cc} >capture
  cat >>capture <<'EOF'
  term="$NANOFIL_TERMS/$(echo "$input" | md5sum | cut -c1-8)-$(basename "$out").terms"
  mv "$out.s" "$term"
  asm="$NANOFIL_TERMS/../asm/$(basename "$out").s"
  ${emit} <"$term" >"$asm"
  as -o "$out" "$asm"
  echo "$out" >>"$NANOFIL_LOG"
  EOF
  chmod +x capture
  make -j4 CC=$PWD/capture LDFLAGS="-Wl,-Map,$out/hello.map" >make.log 2>&1 || { tail -50 make.log; exit 1; }
  ./hello >$out/smoke
  cp hello $out/bin/
  sort -o $out/compiled $out/compiled
  while read -r obj; do
    test -s "$out/asm/$(basename "$obj").s"
    cp --parents "$obj" $out/obj/
  done <$out/compiled
  ln -s ${emit} $out/bin/emit
  ln -s ${pkgs.binutils-unwrapped}/bin/as $out/bin/as
  cat >$out/manifest <<EOF
  revision=${flake.rev}
  source=${flake.outPath}
  hello=${pkgs.hello.src}
  cc=${cc}
  filcc=${filcc}
  backend=${backend}
  emitter=${emit}
  root=$out
  flags=--disable-nls -O checked-terms module_code_allocated
  EOF
  cd $out
  sha256sum terms/* asm/* $(find obj -name '*.o' | sort) bin/hello hello.map >SHA256SUMS
''
