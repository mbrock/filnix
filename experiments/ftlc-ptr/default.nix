# This build lets FTLC check stack accesses before native optimization.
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
    cp ${./pizlo.cpp} src/ir/pizlo.cpp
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

    ulimit -c 0
    for opt in -O0 -O3; do
      FTLC_VERIFY_IR=1 build/ftlc "$opt" --pizlo-stack ${./stack.c} -o stack
      ./stack
      args=()
      for fault in overflow past-end underflow cast oversized; do
        args+=(x)
        status=0
        ./stack "''${args[@]}" || status=$?
        if [ "$status" != 132 ]; then
          echo "$opt $fault: expected SIGILL, got $status" >&2
          exit 1
        fi
      done
    done
    if build/ftlc --pizlo-stack ${./pointers.c} -o unsupported 2>error; then
      echo 'Expected the compiler to reject pointer arguments' >&2
      exit 1
    fi
    grep -F 'unsupported Call' error
  '';
  meta = ftlc.meta // {
    description = "Experimental FTLC with pointer-typed IR and opt-in stack bounds checks";
  };
}
