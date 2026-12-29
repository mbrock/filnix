# This build lets FTLC insert capability checks before native optimization.
{
  bzip2,
  fetchurl,
  ftlc,
  lz4,
  runCommand,
}:
let
  sbase = fetchurl {
    url = "https://dl.suckless.org/sbase/sbase-0.1.tar.gz";
    hash = "sha256-hva7Z7zH3zuno/Edpy6uss9Ywj6aNafbzTFjldk0xjQ=";
  };
  buildSbase = ''
    tar xf ${sbase}
    s=sbase-0.1
    build_sbase() {
      local bin=$1
      shift
      mkdir -p "$bin"
      local -a util=("$@" -O3 -I$s $s/libutil/eprintf.c)
      for tool in basename dirname pwd readlink; do
        FTLC_VERIFY_IR=1 "''${util[@]}" "$s/$tool.c" $s/libutil/fshut.c -o "$bin/$tool"
      done
      for tool in link unlink rmdir; do
        FTLC_VERIFY_IR=1 "''${util[@]}" "$s/$tool.c" -o "$bin/$tool"
      done
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/mkdir.c $s/libutil/{mode,mkdirp,strlcpy}.c -o "$bin/mkdir"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/mkfifo.c $s/libutil/mode.c -o "$bin/mkfifo"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/tee.c $s/libutil/{ealloc,writeall}.c -o "$bin/tee"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/cat.c $s/libutil/{concat,writeall}.c -o "$bin/cat"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/echo.c $s/libutil/{putword,fshut}.c -o "$bin/echo"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/cmp.c $s/libutil/fshut.c -o "$bin/cmp"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/comm.c $s/libutil/{linecmp,fshut}.c -o "$bin/comm"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/tsort.c $s/libutil/{ealloc,fshut}.c -o "$bin/tsort"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/head.c $s/libutil/{strtonum,fshut}.c -o "$bin/head"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/seq.c $s/libutil/{strtonum,estrtod,fshut}.c -o "$bin/seq"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/split.c $s/libutil/{strtonum,parseoffset,strlcpy,fshut}.c -o "$bin/split"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/tail.c $s/libutil/{concat,writeall,ealloc,strtonum}.c $s/libutf/rune.c -o "$bin/tail"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/uuencode.c $s/libutil/fshut.c -o "$bin/uuencode"
      local -a utf=("''${util[@]}" $s/libutil/fshut.c $s/libutf/{fgetrune,rune}.c)
      FTLC_VERIFY_IR=1 "''${utf[@]}" $s/wc.c $s/libutf/{runetype,isspacerune}.c -o "$bin/wc"
      utf+=($s/libutf/fputrune.c $s/libutil/reallocarray.c)
      for tool in expand unexpand; do
        FTLC_VERIFY_IR=1 "''${utf[@]}" "$s/$tool.c" $s/libutil/{ealloc,strtonum,strsep}.c -o "$bin/$tool"
      done
      utf+=($s/libutil/unescape.c $s/libutf/{utf,utftorunestr}.c)
      FTLC_VERIFY_IR=1 "''${utf[@]}" $s/paste.c -o "$bin/paste"
      FTLC_VERIFY_IR=1 "''${utf[@]}" $s/tr.c $s/libutf/{runetype,is*rune,upperrune,lowerrune}.c -o "$bin/tr"
    }
  '';
in
ftlc.overrideAttrs (
  final: _: {
    pname = "ftlc-ptr";
    patches = [ ./ptr.patch ];
    dontPatchELF = true;
    dontStrip = true;
    passthru.bzip2 = runCommand "ftlc-ptr-bzip2-${bzip2.version}" { } ''
      export FTLC_NOCACHE=1 FTLC_VERIFY_IR=1
      tar xf ${bzip2.src}
      cd bzip2-${bzip2.version}
      mkdir -p "$out/bin" "$out/libexec/native"
      sources=(-O3 blocksort.c huffman.c crctable.c randtable.c compress.c decompress.c bzlib.c)
      ${ftlc}/bin/ftlc "''${sources[@]}" bzip2.c -o "$out/libexec/native/bzip2"
      # The heap stream borrows the CLI's buffers. Each command processes
      # one stream at a time, so these buffers can outlive the call.
      substitute bzip2.c checked.c \
        --replace-fail 'UChar   ibuf[5000];' 'static UChar ibuf[5000];' \
        --replace-fail 'UChar   obuf[5000];' 'static UChar obuf[5000];'
      ${final.finalPackage}/bin/ftlc --pizlo-stack "''${sources[@]}" checked.c -o "$out/bin/bzip2"
      ${final.finalPackage}/bin/ftlc --pizlo-stack -O3 bzip2recover.c -o "$out/bin/bzip2recover"
      for i in 1 2 3; do
        for bin in "$out/bin" "$out/libexec/native"; do
          "$bin/bzip2" -"$i" < sample$i.ref | cmp - sample$i.bz2
          "$bin/bzip2" -d < sample$i.bz2 | cmp - sample$i.ref
        done
      done
      "$out/bin/bzip2" -ds < sample3.bz2 | cmp - sample3.ref
      "$out/bin/bzip2" -1k sample1.ref
      cmp sample1.ref.bz2 sample1.bz2
      "$out/bin/bzip2recover" sample1.bz2
      "$out/bin/bzip2" -dc rec00001sample1.bz2 | cmp - sample1.ref
      install -Dm644 -t "$out/share/licenses/bzip2" LICENSE
      echo 'Filnix gives the three bzip2 CLI stream buffers static storage.' > "$out/share/licenses/bzip2/changes"
      cp -r ${ftlc}/share/licenses/ftlc "$out/share/licenses/"
    '';
    passthru.sbase = runCommand "ftlc-ptr-sbase-0.1" { } ''
      export FTLC_NOCACHE=1
      ${buildSbase}
      build_sbase "$out/bin" ${final.finalPackage}/bin/ftlc --pizlo-stack
      build_sbase "$out/libexec/native" ${ftlc}/bin/ftlc
      install -Dm644 -t "$out/share/licenses/sbase" $s/LICENSE $s/libutil/{strtonum,strlcpy,strsep,reallocarray}.c \
        $s/libutf/{rune,runetype,utf}.c $s/libutf/runetype.h
      cp -r ${ftlc}/share/licenses/ftlc "$out/share/licenses/"
    '';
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
        mode=--pizlo-stress checked ${./callbacks.c} null-call cast-call data-call signature offset-call \
          code-load indirect-code-load result-end sort-end sort-overflow search-overflow byte-write void-null \
          changed-call search-signature static-search-end
        checked ${./objects.c} returned-end returned-before global-end string-end readonly \
          escaped-return escaped-store escaped-copy byte-store partial-copy source-end \
          destination-end cast-store global-escape unaligned overlap argv-end argument-end shadowless-copy inline-escape
        for flag in --pizlo-stack --pizlo-stress; do
          mode=$flag checked ${./heap.c} overrun interior-free double-free stack-free forged-free \
            stack-escape empty freed-alias reused-address loop-end loop-short loop-readonly loop-free loop-cast
        done
        mode=--pizlo-stress checked ${./libc.c} old-realloc interior-realloc unterminated freed-string \
          read-past read-only write-past compare-right compare-left short-read no-shadow \
          strcpy-overrun memchr-overrun freed-duplicate truncated-slot unterminated-number \
          short-endptr forged-endptr readonly-endptr errno-past stack-endptr message-write message-end unknown-write
        test "$(cat output)" = atcat
        PZ_TEST=Abc mode=--pizlo-stress checked ${./posix.c} env-before env-end env-write env-name \
          link-target cwd-size stat-size clock-readonly pipe-size wait-size readlink-size fdopen-mode \
          case-end time-size readlink-shadow
        mode=--pizlo-stress checked ${./streams.c} partial-element read-past product-overflow \
          read-only bad-stream null-stream sprintf-overrun snprintf-overrun terminator \
          unterminated-path unterminated-mode bad-fgets inflated-capacity string-past stat-short stat-readonly
        mode=--pizlo-stress checked ${./varargs.c} string-past forged-string exhausted empty \
          unterminated-format open-path missing-mode perror-string remove-path scan-terminator \
          scan-width scan-readonly scan-source scan-forged scan-shadow
        printf x | cmp - output
        mode=--pizlo-stress checked src/tools/train/memory.c
        checked src/tools/train/hello.c
        printf 'hello\nworld 42\n' | cmp - output
        for train in ints usage files; do
          # The usage diagnostic includes argv[0]. Run both under the same name.
          ${ftlc}/bin/ftlc "$opt" src/tools/train/$train.c -o program
          ./program < input > expected 2>&1
          FTLC_VERIFY_IR=1 build/ftlc --pizlo-stress "$opt" src/tools/train/$train.c -o program
          ./program < input > output 2>&1
          cmp expected output
        done
      done
      # A later definition can change the signature without adding a target.
      echo 'int f(int); int (*fp)(int) = f; int main(void) { return fp(17) != 18; }' > caller.c
      for order in 'caller.c callee.c' 'callee.c caller.c'; do
        echo 'int f(int x) { return x + 1; }' > callee.c
        FTLC_VERIFY_IR=1 build/ftlc -O3 --pizlo-stack $order -o checked
        ./checked
        for params in 'int x, int y' 'long x'; do
          echo "int f($params) { return x + 1; }" > callee.c
          if build/ftlc -O3 --pizlo-stack $order -o checked 2>error; then
            echo "Expected rejection: f($params) in $order" >&2
            exit 1
          fi
          grep -F 'incompatible declarations' error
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
      # The utilities share a variadic error reporter. Exercise both the
      # normal data path and the path that forwards a va_list to vfprintf.
      ${buildSbase}
      build_sbase . build/ftlc --pizlo-stress
      ./echo -n one two > words
      printf 'one two' | cmp - words
      printf 'a\0b\377' > bytes
      ./mkdir -p -m 750 tree/leaf
      ./mkdir -p tree/leaf
      test "$(stat -c %a tree/leaf)" = 750
      ./mkfifo tree/fifo
      test -p tree/fifo
      ./unlink tree/fifo
      ./tee -i tree/leaf/data < bytes | cmp - bytes
      ./link tree/leaf/data hard
      ./unlink tree/leaf/data
      cmp hard bytes
      ln -s tree/leaf sym
      test "$(./readlink sym)" = tree/leaf
      test "$(./readlink -f sym)" = "$PWD/tree/leaf"
      test "$(./basename tree/leaf.txt/ .txt)" = leaf
      test "$(./dirname tree/leaf/)" = tree
      (cd sym; test "$(../../pwd -L)" = "$PWD"; test "$(../../pwd -P)" = "$(pwd -P)")
      ./unlink sym
      ./rmdir -p tree/leaf
      test ! -e tree
      cat words input bytes > expected
      ./cat words - bytes < input > output
      cmp expected output
      ./cmp expected output
      status=0
      ./cmp -s words output || status=$?
      test "$status" = 1
      status=0
      ./cat missing words > output 2> error || status=$?
      test "$status" = 1
      cmp words output
      grep -Fx './cat: open missing: No such file or directory' error
      printf 'a\nc\n' > left
      printf 'a\nb\n' | ./comm left - > output
      printf '\t\ta\n\tb\nc\n' | cmp - output
      # A single long line forces getline to grow while the graph is live.
      printf 'a b\nb c %0200d c c d' 0 | ./tsort > output
      printf '%0200d\na\nb\nc\nd\n' 0 | cmp - output
      ./seq -w 8 0.5 10 > numbers
      ./head -n 3 numbers > output
      printf '08.0\n08.5\n09.0\n' | cmp - output
      ./tail -n 2 numbers > output
      printf '09.5\n10.0\n' | cmp - output
      ./tail -n +2 < numbers > output
      printf '08.5\n09.0\n09.5\n10.0\n' | cmp - output
      chmod 640 bytes
      ./uuencode bytes msg > output
      printf 'begin 640 msg\n$80!B_P\140\140\n\140\nend\n' | cmp - output
      ./uuencode -m bytes msg > output
      printf 'begin-base64 640 msg\nYQBi/w==\n====\n' | cmp - output
      printf 'a\tbc\néσ　猫\n' > unicode
      ./wc -lwm < unicode > output
      printf '2 4 10\n' | cmp - output
      ./tr '[:lower:]' '[:upper:]' < unicode > output
      printf 'A\tBC\nÉΣ　猫\n' | cmp - output
      ./expand -t 4 unicode > expanded
      printf 'a   bc\néσ　猫\n' | cmp - expanded
      ./unexpand -a -t 4 expanded | cmp - unicode
      ./paste -sd 'λ' unicode > output
      printf 'a\tbcλéσ　猫\n' | cmp - output
      status=0
      ./wc . 2> error || status=$?
      test "$status" = 1
      grep -Fx 'fgetrune .: Is a directory' error
      ./split -d -b 0xa numbers chunk
      cat chunk00 chunk01 chunk02 | cmp - numbers
      status=0
      ./head -n 9223372036854775808 numbers 2> error || status=$?
      test "$status" = 1
      grep -Fx './head: strtonum 9223372036854775808: too large' error
      for source in 'unsigned long __pz_budget = 1; int main(void) { return 0; }' \
        'extern unsigned char *__ftl_cls_map[8192]; int main(void) { __ftl_cls_map[0] = 0; }' \
        'unsigned long *p = &__pz_budget; int main(void) { return *p; }' \
        'int main(void) { return __pz_start(0, 0) != 0; }' \
        'long __pz_target(void *p, struct __pz_desc *d) { return 3; } int main(void) { return 0; }' \
        'int main(void) { long (*f)(void *, struct __pz_desc *) = __pz_target; return f(0, 0); }' \
        'int main(void) { return __pz_target(0, 0); }' \
        'int main(void) { return __pz_collect(0); }'; do
        echo "$source" > private.c
        if build/ftlc --pizlo-stack private.c -o unsupported 2>error; then
          echo "Expected rejection: $source" >&2
          exit 1
        fi
        grep -E 'reserved runtime (data|function)|unsupported static address|unsupported Call' error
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
)
