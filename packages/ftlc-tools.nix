# The driver selects the same checked compilers that build Nix packages.
# The separate ftlc package keeps plain builds independent of both runtimes.
{
  runCommand,
  runtimeShell,
  ftlc,
  pkgsFtlcChecked,
  pkgsFtlcCheckedSmall,
  binutils,
}:
runCommand "ftlc-tools" { meta.mainProgram = "ftlc"; } ''
  mkdir -p "$out/bin"
  cat > "$out/bin/ftlc" <<'EOF'
  #!${runtimeShell}
  set -eu
  checked=0
  gc=
  if [[ ''${0##*/} == ftlc-checked ]]; then checked=1; fi
  if [[ ''${1-} == run ]]; then
    if (( checked )); then
      echo 'ftlc-checked: compile with -o and run the checked executable separately' >&2
      exit 2
    fi
    exec ${ftlc}/bin/ftlc "$@"
  fi
  args=()
  while (( $# )); do
    case $1 in
      -fchecked-pointers) checked=1 ;;
      -fuse-gc=fugc|-fuse-gc=small) gc=''${1#*=} ;;
      -fuse-gc=*) echo "ftlc: expected -fuse-gc=fugc or -fuse-gc=small" >&2; exit 2 ;;
      --) args+=("$@"); break ;;
      -o|-I|-D|-U|-L|-l|-include|-isystem|-iquote|-idirafter|-imacros|-Xlinker|-Xpreprocessor|-Xassembler|-x|-MT|-MF|-MQ)
        args+=("$1")
        if (( $# > 1 )); then shift; args+=("$1"); fi ;;
      --help|-help|help)
        echo '  -fchecked-pointers   add runtime pointer checks when linking (also: ftlc-checked)'
        echo '  -fuse-gc=<name>      fugc (default) or small (single-threaded)'
        args+=("$1") ;;
      *) args+=("$1") ;;
    esac
    shift
  done
  if (( ! checked )); then
    if [[ -n $gc ]]; then
      echo 'ftlc: -fuse-gc requires -fchecked-pointers' >&2
      exit 2
    fi
    exec ${ftlc}/bin/ftlc "''${args[@]}"
  fi
  case ''${gc:-fugc} in
    fugc) exec ${pkgsFtlcChecked.stdenv.cc}/bin/ftlc "''${args[@]}" ;;
    small) exec ${pkgsFtlcCheckedSmall.stdenv.cc}/bin/ftlc "''${args[@]}" ;;
  esac
  EOF
  chmod +x "$out/bin/ftlc"
  ln -s ftlc "$out/bin/ftlc-checked"

  ulimit -c 0
  echo 'int main(int argc, char **argv) { int a[2] = {4,7}; return a[argc] != 7; }' > main.c
  "$out/bin/ftlc" main.c -o plain
  ./plain
  "$out/bin/ftlc" -fchecked-pointers main.c -o checked
  "$out/bin/ftlc-checked" -c main.c -o main.o
  "$out/bin/ftlc-checked" -fuse-gc=small main.o -o small
  ${binutils}/bin/readelf -d checked | grep -F '[libpizlo.so]'
  ${binutils}/bin/readelf -d small | grep -F '[libc.so.6]'
  for exe in checked small; do
    ./$exe
    status=0
    ./$exe overflow || status=$?
    test "$status" = 132
  done
  if "$out/bin/ftlc" -fuse-gc=small main.c; then exit 1; fi
''
