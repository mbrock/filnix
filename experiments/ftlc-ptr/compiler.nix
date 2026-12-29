# This build lets FTLC insert capability checks before native optimization.
{ ftlc, lz4 }:
ftlc.overrideAttrs {
  pname = "ftlc-ptr";
  patches = [ ./ptr.patch ];
  dontPatchELF = true;
  dontStrip = true;
  preBuild = ''
    export FTLC_NOCACHE=1
    CXX=${ftlc}/bin/ftlc
    cp ${./pizlo.cpp} src/ir/pizlo.cpp
    cp ${./runtime.c} src/rt/runtime/pizlo.c
    echo pizlo.c >> src/rt/runtime/order.txt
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
    checked() {
      local source=$1 fault status
      local -a args=()
      shift
      FTLC_VERIFY_IR=1 build/ftlc "$opt" "''${mode:---pizlo-stack}" "$source" -o checked
      ./checked < input > output
      for fault in "$@"; do
        args+=(x)
        status=0
        ./checked "''${args[@]}" < input || status=$?
        if [ "$status" != 132 ]; then
          echo "$source $opt $fault: expected SIGILL, got $status" >&2
          exit 1
        fi
      done
    }
    printf x > input
    for opt in -O0 -O3; do
      checked ${./stack.c} overflow past-end underflow cast oversized
      checked ${./pointers.c}
      checked ${./objects.c} returned-end returned-before global-end string-end readonly \
        escaped-return escaped-store escaped-copy byte-store partial-copy source-end \
        destination-end cast-store global-escape unaligned overlap argv-end argument-end
      for flag in --pizlo-stack --pizlo-stress; do
        mode=$flag checked ${./heap.c} overrun interior-free double-free stack-free forged-free \
          stack-escape empty freed-alias reused-address
      done
      mode=--pizlo-stress checked ${./libc.c} old-realloc interior-realloc unterminated freed-string \
        read-past read-only write-past compare-right compare-left short-read no-shadow \
        strcpy-overrun memchr-overrun freed-duplicate truncated-slot
      test "$(cat output)" = atcat
      mode=--pizlo-stress checked ${./streams.c} partial-element read-past product-overflow \
        read-only bad-stream null-stream sprintf-overrun snprintf-overrun terminator \
        unterminated-path unterminated-mode bad-fgets string-past
      mode=--pizlo-stress checked src/tools/train/memory.c
      checked src/tools/train/hello.c
      printf 'hello\nworld 42\n' | cmp - output
      for train in ints usage; do
        # The usage diagnostic includes argv[0]. Run both under the same name.
        ${ftlc}/bin/ftlc "$opt" src/tools/train/$train.c -o program
        ./program > expected 2>&1
        FTLC_VERIFY_IR=1 build/ftlc --pizlo-stress "$opt" src/tools/train/$train.c -o program
        ./program > output 2>&1
        cmp expected output
      done
    done
    # Build the library and its example together. Upstream checks the
    # decompressed length and compares every byte with the original.
    lz4=(-O3 -I${lz4.src}/lib ${lz4.src}/lib/lz4.c)
    ${ftlc}/bin/ftlc "''${lz4[@]}" ${lz4.src}/examples/simple_buffer.c -o native
    FTLC_VERIFY_IR=1 build/ftlc --pizlo-stress "''${lz4[@]}" ${lz4.src}/examples/simple_buffer.c -o checked
    ./native > expected
    ./checked > output
    cmp expected output
    for example in doubleBuffer lineByLine ringBuffer; do
      FTLC_VERIFY_IR=1 build/ftlc --pizlo-stress "''${lz4[@]}" \
        ${lz4.src}/examples/blockStreaming_$example.c -o checked
      cp ${lz4.src}/lib/lz4.c "$example.txt"
      ./checked "$example.txt"
      cmp "$example.txt" "$example.txt".lz4s*.dec
    done
    for source in 'unsigned long __pz_budget = 1; int main(void) { return 0; }' \
      'extern unsigned char *__ftl_cls_map[8192]; int main(void) { __ftl_cls_map[0] = 0; }' \
      'unsigned long *p = &__pz_budget; int main(void) { return *p; }' \
      'int main(void) { return __pz_start(0, 0) != 0; }' \
      'int main(void) { return __pz_collect(0); }'; do
      echo "$source" > private.c
      if build/ftlc --pizlo-stack private.c -o unsupported 2>error; then
        echo "Expected rejection: $source" >&2
        exit 1
      fi
      grep -E 'reserved runtime data|unsupported static address|unsupported Call' error
    done
    echo 'static int x; static int *p = (int *)(unsigned long)&x; int main(void) { return *p; }' > cast.c
    build/ftlc cast.c -o native
    if build/ftlc --pizlo-stack cast.c -o unsupported 2>error; then
      echo 'A static integer cast must not become a pointer relocation' >&2
      exit 1
    fi
    grep -F 'global initializer is not a compile-time constant' error
  '';
  meta = ftlc.meta // {
    description = "Experimental FTLC with pointer-typed IR and opt-in capability checks";
  };
}
