# Runs the Fil-C js140 shell on ./spidermonkey-smoke.js (regular
# expressions, Intl including the ICU4X segmenter, which is Rust compiled by
# the Fil-C rustc, and JSON) and ./spidermonkey-gc.js, which builds and drops
# object graphs and forces full collections. Also checks that js140 is a
# Fil-C program and that the Rust linked into libmozjs is pizlonated.
{
  runCommandCC,
  spidermonkey_140,
}:
runCommandCC "filc-spidermonkey-check" { } ''
  js=${spidermonkey_140}/bin/js140
  readelf -l $js | grep -q 'interpreter: .*/ld-fil1-'
  # encoding_rs's C API comes from the jsrust crate.
  n=$(nm -D ${spidermonkey_140}/lib/libmozjs-140.so | grep -c 'pizlonated_encoding_' || true)
  echo "pizlonated encoding_rs symbols: $n"
  test "$n" -gt 0

  $js ${./spidermonkey-smoke.js} | tee $out
  $js ${./spidermonkey-gc.js} | tee -a $out
  grep -qx 'smoke ok' $out
  grep -qx 'gc ok' $out
''
