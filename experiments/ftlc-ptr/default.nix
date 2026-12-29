# This build lets us inspect FTLC's pointer types before native optimization.
let
  filnix = builtins.getFlake (toString ../..);
  inherit (filnix.packages.x86_64-linux) ftlc;
in
ftlc.overrideAttrs {
  pname = "ftlc-ptr";
  patches = [ ./ptr.patch ];
  dontPatchELF = true;
  dontStrip = true;
  preBuild = ''
    export FTLC_NOCACHE=1
    CXX=${ftlc}/bin/ftlc
  '';
  postCheck = ''
    build/ftlc -O3 ${./pointers.c} -o pointers
    ./pointers
    build/ftlc -S -O0 --emit-ptr-ir ${./pointers.c} > raw.ir
    build/ftlc -S -O1 --emit-ptr-ir ${./pointers.c} > promoted.ir
    check() {
      sed -n "/^func $1(/,/^}/p" promoted.ir | grep -F "$2" || {
        echo "Expected $2 in $1" >&2
        exit 1
      }
    }
    sed -n '/^func walk(/,/^}/p' raw.ir | grep -F 'Store.ptr'
    check offset 'offset(ptr, i64) -> ptr'
    check offset ':ptr = Add'
    check scale ':i64 = Add'
    check distance ':i64 = Sub'
    check roundtrip ':i64 = PtrToInt'
    check roundtrip ':ptr = IntToPtr'
    check choose ':ptr = Phi'
    check walk ':ptr = Phi'
    check walk ':i64 = Phi'
    check move_ptr 'Load.ptr'
    check move_ptr 'Store.ptr'
    check move_word 'Load.i64'
    check move_word 'Store.i64'
    check move_bytes 'Call @memcpy'
    check pack 'Store.ptr'
    check unpack 'Load.ptr'
    for source in src/tools/train/*.{c,cpp}; do
      build/ftlc --emit-ptr-ir -O3 "$source" >/dev/null
    done
  '';
  meta = ftlc.meta // {
    description = "Experimental FTLC with opt-in pointer-typed IR dumps";
  };
}
