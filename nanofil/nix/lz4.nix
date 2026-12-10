# lz4 1.10.0 built entirely by nanofil. Every object of the lz4 program
# (liblz4, lz4frame, lz4hc and xxhash included) is compiled through
# nanofil-cc, and its output must be byte for byte the same as a
# filcc-built lz4's at several levels and modes, on deterministic text
# and random data, with each build decompressing the other's output.
# Once per middle-end, register and check-reuse choice, each in its own
# derivation (configurations.nix); the comparisons also run under
# FUGC_SCRIBBLE and FUGC_VERIFY. The source is unpatched: --list shows
# file sizes through lz4io's x87 long double LZ4IO_toHuman.
{
  pkgs,
  filcc,
  gallinaCompiler ? null,
}:
assert pkgs.lz4.version == "1.10.0";
let
  helpers = import ./program-check.nix { inherit pkgs; };
  ccFor = helpers.mkCcSelector { inherit filcc gallinaCompiler; };
  src = pkgs.lz4.src;
  unpack = ''
    unpack() {
      cp -r $src $1
      chmod -R u+w $1
    }
  '';
  reference = pkgs.runCommandCC "nanofil-lz4-reference" { inherit src; } ''
    ${unpack}
    unpack ref
    make -C ref/programs -j$NIX_BUILD_CORES CC=${filcc}/bin/clang lz4 >/dev/null
    mkdir -p $out/bin
    cp ref/programs/lz4 $out/bin/
  '';
  configurations = removeAttrs helpers.extendedConfigs [ "O-temps" ];
in
import ./configurations.nix { inherit pkgs; } "nanofil-lz4" configurations (
  label: opt:
  pkgs.runCommandCC "nanofil-lz4-${label}" { inherit src; } ''
    cc=${ccFor label}
    ref=${reference}/bin/lz4
    ${unpack}
    cp ${helpers.compressionCorpus}/text text
    head -c 1000000 ${helpers.compressionCorpus}/random > random
    cat text random text > mixed

    echo "== lz4, nanofil ${opt}"
    unpack nf
    export NANOFIL_OPT="${opt}" NANOFIL_LOG=$PWD/nanofil.log
    make -C nf/programs -j$NIX_BUILD_CORES CC=$cc lz4
    ${helpers.checkAllObjects {
      dir = "nf";
      name = "lz4";
    }}
    for env in "" "FUGC_SCRIBBLE=1 FUGC_VERIFY=1"; do
      for f in text random mixed; do
        for mode in -1 -9 -12 --fast=3 -BD --favor-decSpeed; do
          $ref -q $mode <$f >$f.ref.lz4
          env $env nf/programs/lz4 -q $mode <$f >$f.nf.lz4
          cmp $f.ref.lz4 $f.nf.lz4
          env $env nf/programs/lz4 -q -d <$f.ref.lz4 | cmp - $f
          $ref -q -d <$f.nf.lz4 | cmp - $f
        done
      done
      # A frame listing reads headers through lz4frame's by-value structs
      # and shows sizes as long double.
      $ref -q -f -9 text t.lz4
      $ref --list t.lz4 >list.ref
      env $env nf/programs/lz4 --list t.lz4 >list.nf
      diff -u list.ref list.nf
      echo "lz4 matches filcc's lz4 byte for byte ($env)"
    done
    touch $out
  ''
)
