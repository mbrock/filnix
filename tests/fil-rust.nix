# The NixOS profile must select Fil-Rust even for short-lived processes
# that exit before filc-ps runs. Check the installed programs directly.
{ pkgs, systemPkgs }:
let
  inherit (systemPkgs)
    fish
    nixos-init
    makeInitrdNGTool
    switch-to-configuration-ng
    ;
in
pkgs.runCommand "fil-rust-nixos" { nativeBuildInputs = [ pkgs.binutils ]; } ''
  export FILC_EXIT_ON_PANIC=1 HOME=$TMPDIR
  for bin in ${fish}/bin/fish ${nixos-init}/bin/nixos-init \
      ${makeInitrdNGTool}/bin/make-initrd-ng ${switch-to-configuration-ng}/bin/switch-to-configuration; do
    readelf -d "$bin" > dynamic
    grep -F '[libpizlo.so]' dynamic
    grep -F '[libc.so.6666]' dynamic
  done

  test "$(${fish}/bin/fish --no-config -c 'string upper (echo fish)')" = FISH
  mkdir root
  echo '[{"source":"${nixos-init}/bin/resolve-in-root","target":"bin/resolve"}]' > input.json
  ${makeInitrdNGTool}/bin/make-initrd-ng input.json root
  test -x root/${nixos-init}/bin/resolve-in-root
  test "$(${nixos-init}/bin/resolve-in-root "$PWD/root" /bin/resolve)" = ${nixos-init}/bin/nixos-init

  status=0
  ${switch-to-configuration-ng}/bin/switch-to-configuration 2>usage || status=$?
  test "$status" = 1
  grep -F 'Usage: switch-to-configuration' usage
  touch $out
''
