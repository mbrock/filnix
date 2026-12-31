# nanofil-cc builds C packages with nanofil. For a single .c file with -c,
# filcc preprocesses with the same flags, nanofil compiles with $NANOFIL_OPT
# and GNU as assembles the object. The wrapper appends the object's name
# to $NANOFIL_LOG. The option -std=c23 or -std=gnu23 also
# sets NANOFIL_STD=c23, so nanofil reads C23's keywords, and C90 modes or
# -fgnu89-inline set NANOFIL_STD=gnu89, for GNU inline semantics; -fno-builtin,
# -fno-builtin-memcpy, -fno-builtin-memmove and -ffreestanding keep every
# memcpy and memmove a call (--memcpy=call); -fno-inline and -O0 select
# --inline=none; -fcommon sets NANOFIL_COMMON=1, so tentative
# definitions are common (weak) symbols; -fno-math-errno sets
# NANOFIL_MATH_ERRNO=0, so __builtin_sqrt is the IR's sqrt rather than a
# call of libm's, which sets errno. __SIZEOF_INT128__ and
# __BITINT_MAXWIDTH__ are not defined, since nanofil refuses __int128 and
# has no _BitInt. With NANOFIL_KEEP_I=DIR the preprocessed file is
# also copied into DIR. filcc links with eager binding so the first call
# to a getter cannot write a lazy binding slot. On SWI, nanofil
# runs from a saved state built here, which starts in 0.05 s instead of
# 0.26 s. With terms = true (rocq-gate.nix) a compile instead writes the
# checked module nanofil would emit (`checked-terms`) into
# $NANOFIL_TERMS and takes the object from filcc, so the build still
# links. By default, -O uses the compiler extracted from Rocq. Set
# compiler to "gallina" or "prolog" to pin either compiler for all inputs.
{
  pkgs,
  filcc,
  compiler ? if terms then "prolog" else "auto",
  # Pre-built Gallina frontend derivation (frontend.nix's compiler); avoids
  # re-evaluating frontend.nix across program checks.
  gallinaCompiler ? null,
  # The nanofil tree to run; defaults to only bin/ and src/ so edits to docs,
  # Rocq proofs, web, or tests do not invalidate package builds.
  src ? pkgs.lib.fileset.toSource {
    root = ../.;
    fileset = pkgs.lib.fileset.unions [
      ../bin
      ../src
    ];
  },
  terms ? false,
}:
assert builtins.elem compiler [
  "auto"
  "gallina"
  "prolog"
];
assert !terms || compiler == "prolog";
let
  isGallina = compiler == "gallina";
  gallinaBin =
    if gallinaCompiler != null then
      gallinaCompiler
    else
      (import ./frontend.nix { inherit pkgs; }).compiler;
  nanofilBin = pkgs.lib.fileset.toSource {
    root = ../.;
    fileset = ../bin;
  };
  nanofil =
    if isGallina then
      pkgs.runCommand "nanofil-bin" { } ''
        cp -r ${nanofilBin} $out
        chmod -R u+w $out
        patchShebangs $out/bin
      ''
    else
      pkgs.runCommand "nanofil-src" { nativeBuildInputs = [ pkgs.swi-prolog ]; } ''
        cp -r ${src} $out
        chmod -R u+w $out
        patchShebangs $out/bin
        $out/bin/nanofil --save-state $out/nanofil.state
      '';
in
pkgs.writeShellScript "nanofil-cc" ''
  set -eu
  PATH=${
    pkgs.lib.optionalString (!isGallina) "${pkgs.swi-prolog}/bin:"
  }${pkgs.binutils-unwrapped}/bin:$PATH
  ${
    if isGallina then
      ''
        export NANOFIL_COMPILER=gallina
      ''
    else
      ''
        export NANOFIL_STATE=''${NANOFIL_STATE-${nanofil}/nanofil.state}
        ${pkgs.lib.optionalString (
          compiler == "prolog"
        ) "export NANOFIL_COMPILER=prolog"}
      ''
  }
  ${pkgs.lib.optionalString (compiler != "prolog") ''
    export NANOFIL_GALLINA=${gallinaBin}/bin/nanofil-frontend FILCC=${filcc}/bin/clang
  ''}
  out= src= compile= copies= inline= args=() link=(-Wl,-z,now,-z,relro)
  while [ $# -gt 0 ]; do
    case $1 in
      -c) compile=1; link=() ;;
      -E|-S|-M|-MM|-fsyntax-only|-r) link=(); args+=("$1") ;;
      -o) out=$2; shift ;;
      -std=c23|-std=gnu23|-std=c2x|-std=gnu2x) export NANOFIL_STD=c23; args+=("$1") ;;
      -std=c89|-std=c90|-std=gnu89|-std=gnu90|-std=iso9899:1990|-std=iso9899:199409|-ansi|-fgnu89-inline)
        export NANOFIL_STD=gnu89; args+=("$1") ;;
      -std=*) unset NANOFIL_STD; args+=("$1") ;;
      -fno-builtin|-fno-builtin-memcpy|-fno-builtin-memmove|-ffreestanding)
        copies=--memcpy=call; args+=("$1") ;;
      -fno-inline|-O0) inline=--inline=none; args+=("$1") ;;
      -fcommon) export NANOFIL_COMMON=1; args+=("$1") ;;
      -fno-common) unset NANOFIL_COMMON; args+=("$1") ;;
      -fno-math-errno) export NANOFIL_MATH_ERRNO=0; args+=("$1") ;;
      -fmath-errno) unset NANOFIL_MATH_ERRNO; args+=("$1") ;;
      *.c) src=$1; args+=("$1") ;;
      *) args+=("$1") ;;
    esac
    shift
  done
  if [ -z "$compile" ] || [ -z "$src" ]; then
    exec ${filcc}/bin/clang "''${args[@]}" "''${link[@]}" ''${out:+-o "$out"}
  fi
  : "''${out:=$(basename "''${src%.c}").o}"
  # nanofil refuses __int128 and has no _BitInt, so neither is
  # advertised (c_pp.pl).
  ${filcc}/bin/clang "''${args[@]}" -U__SIZEOF_INT128__ -U__BITINT_MAXWIDTH__ -E -o "$out.i"
  input=$(realpath "$out.i")
  # The Gallina backend's check compiles the same input again
  # (nix/backend.nix).
  if [ -n "''${NANOFIL_KEEP_I:-}" ]; then
    cp "$input" "$NANOFIL_KEEP_I/$(echo "$input" | md5sum | cut -c1-8)-$(basename "$out").i"
  fi
  # Trealla resolves transitive module imports relative to the working
  # directory. Keep package builds usable on either Prolog host.
  compile() {
    ${
      if isGallina then
        ''
          ${nanofil}/bin/nanofil ''${NANOFIL_OPT:-} $copies $inline ${
            if terms then "checked-terms" else "cc"
          } "$input" </dev/null >"$out.s" 2>"$out.err"
        ''
      else
        ''
          (cd ${nanofil}/src && ../bin/nanofil ''${NANOFIL_OPT:-} $copies $inline ${
            if terms then "checked-terms" else "cc"
          } "$input" \
            </dev/null) >"$out.s" 2>"$out.err"
        ''
    }
  }
  # Every compile gets SWI's default 1 GB stack first, so parallel
  # builds meet a larger one only where it is needed. One that overflows
  # it (gettext's 34 MB tree-sitter OCaml parser, about 11M tokens) is
  # compiled again, once, with a 4 GB limit.
  if ! compile; then
    if [ -n "''${NANOFIL_STACK_LIMIT:-}" ] || ! grep -q 'resource_error(stack)' "$out.err"; then
      cat "$out.err" >&2
      exit 1
    fi
    echo "nanofil-cc: $src overflowed the 1 GB stack; compiling it again with NANOFIL_STACK_LIMIT=4000000000" >&2
    export NANOFIL_STACK_LIMIT=4000000000
    compile || { cat "$out.err" >&2; exit 1; }
  fi
  cat "$out.err" >&2
  ${
    if terms then
      ''mv "$out.s" "$NANOFIL_TERMS/$(echo "$input" | md5sum | cut -c1-8)-$(basename "$out").terms"; ${filcc}/bin/clang "''${args[@]}" -c -o "$out"''
    else
      ''as -o "$out" "$out.s"''
  }
  rm "$out.i" ${pkgs.lib.optionalString (!terms) ''"$out.s" ''}"$out.err"
  echo "$out" >>"''${NANOFIL_LOG:-/dev/null}"
''
