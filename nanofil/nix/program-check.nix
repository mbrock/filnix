# This file provides shared helpers for nanofil's real-program build checks.
# It builds the Prolog and Gallina nanofil-cc wrappers once per check, supplies
# a deterministic compression corpus without referencing the nanofil source
# tree, and standardizes filename-level object-completeness verification.
{ pkgs }:
let
  standardConfigs = {
    plain = "";
    gallina = "";
    O = "-O";
  };

  extendedConfigs = {
    plain = "";
    gallina = "";
    O = "-O";
    O-branches-reference = "-O --branches=reference";
    O-stack = "-O --registers=stack";
    reuse = "--checks=reuse";
    O-reuse = "-O --checks=reuse";
    O-refchecks = "-O --checks=reference";
    O-half = "-O --checks=half";
    O-temps = "-O --registers=temps";
  };

  mkCcSelector =
    {
      filcc,
      gallinaCompiler ? null,
      src ? null,
    }:
    let
      srcArg = pkgs.lib.optionalAttrs (src != null) { inherit src; };
      prolog = import ./nanofil-cc.nix (
        {
          inherit pkgs filcc;
          compiler = "prolog";
        }
        // srcArg
      );
      gallina = import ./nanofil-cc.nix (
        {
          inherit pkgs filcc gallinaCompiler;
          compiler = "gallina";
        }
        // srcArg
      );
    in
    label:
    if
      label == "O" || label == "optimized" || pkgs.lib.hasPrefix "gallina" label
    then
      gallina
    else
      prolog;

  # Compare sorted object filenames (not just counts) so no object can silently
  # come from clang, and export `objects` as the count for downstream hooks.
  checkAllObjects =
    {
      dir ? ".",
      log ? "nanofil.log",
      name,
    }:
    ''
      find ${dir} -name '*.o' -printf '%f\n' | sort >"$TMPDIR/objects"
      sed 's|.*/||' ${log} | sort -u >"$TMPDIR/compiled"
      test -s "$TMPDIR/objects"
      diff -u "$TMPDIR/objects" "$TMPDIR/compiled"
      objects=$(wc -l <"$TMPDIR/objects")
      echo "nanofil compiled every one of $objects ${name} objects"
    '';

  # Deterministic text and incompressible random inputs for zlib, bzip2 and lz4,
  # independent of nanofil's own source tree and free of /dev/urandom.
  compressionCorpus =
    pkgs.runCommand "nanofil-compression-corpus"
      { nativeBuildInputs = [ pkgs.python3 ]; }
      ''
        mkdir -p $out work/zlib work/bzip2
        tar -xf ${pkgs.zlib.src} -C work/zlib --strip-components=1
        tar -xf ${pkgs.bzip2.src} -C work/bzip2 --strip-components=1
        LC_ALL=C find work -type f \( -name '*.c' -o -name '*.h' -o -name '*.txt' -o -name 'README*' \) \
          | LC_ALL=C sort | xargs cat >$out/text
        python3 - <<'PY' >$out/random
        import hashlib, sys
        out = sys.stdout.buffer
        for i in range(62500): # 62500 * 32 = 2,000,000 bytes
            out.write(hashlib.sha256(f"nanofil-corpus-{i}".encode()).digest())
        PY
      '';
in
{
  inherit
    standardConfigs
    extendedConfigs
    mkCcSelector
    checkAllObjects
    compressionCorpus
    ;
}
