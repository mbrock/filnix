# dash 0.5.13.6 built entirely by nanofil, with filnix's dash port patch
# (fork for vfork: a vforked child would share the collector's heap).
# Every object of dash must come from nanofil (its build-time generators
# are compiled straight to executables by configure's CC_FOR_BUILD,
# filcc, and leave no objects). A deterministic workload of shell scripts
# (workloads/dash.sh) must print byte for byte what a filcc-built dash
# prints, plainly and under FUGC_SCRIBBLE and FUGC_VERIFY, across
# plain, -O, and the Gallina compiler in parallel derivations.
{
  pkgs,
  filcc,
  gallinaCompiler ? null,
}:
assert pkgs.dash.version == "0.5.13.6";
let
  helpers = import ./program-check.nix { inherit pkgs; };
  ccFor = helpers.mkCcSelector { inherit filcc gallinaCompiler; };
  src = pkgs.dash.src;
  workload = ./workloads/dash.sh;
  unpack = ''
    mkdir dash
    tar -xf $src -C dash --strip-components=1
    cd dash
    patch -p1 <${../../ports/patch/dash-0.5.13.6.patch}
    CC=${filcc}/bin/clang ./configure >configure.log 2>&1 ||
      { cat configure.log; exit 1; }
  '';
  reference = pkgs.runCommandCC "nanofil-dash-reference" { inherit src; } ''
    ${unpack}
    make -j$NIX_BUILD_CORES >make.log 2>&1 || { cat make.log; exit 1; }
    cp src/dash ../dash.ref
    mkdir $out
    (mkdir ../w.ref && cd ../w.ref && bash ${workload} ../dash.ref >$out/ref.out)
  '';
in
import ./configurations.nix { inherit pkgs; } "nanofil-dash"
  helpers.standardConfigs
  (
    label: opt:
    pkgs.runCommandCC "nanofil-dash-${label}" { inherit src; } ''
      cc=${ccFor label}
      ref=${reference}/ref.out
      ${unpack}
      echo "== dash, nanofil ${opt}"
      export NANOFIL_OPT="${opt}" NANOFIL_LOG=$PWD/nanofil.log
      make -j$NIX_BUILD_CORES CC=$cc
      ${helpers.checkAllObjects { name = "dash"; }}
      for env in "" "FUGC_SCRIBBLE=1 FUGC_VERIFY=1"; do
        rm -rf ../w.nf && mkdir ../w.nf
        (cd ../w.nf && env $env bash ${workload} ../dash/src/dash >../nf.out)
        diff -u $ref ../nf.out
        echo "dash matches filcc's dash on $(grep -c '^### script' $ref) scripts ($env)"
      done
      touch $out
    ''
  )
