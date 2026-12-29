# This build lets FTLC insert capability checks before native optimization.
{
  bzip2,
  fetchurl,
  ftlc,
  lua5_4,
  lz4,
  runCommand,
  unzip,
  zlib,
  zstd,
}:
let
  luaTests = fetchurl {
    url = "https://www.lua.org/tests/lua-${lua5_4.version}-tests.tar.gz";
    hash = "sha256-fZcYRfVF/8CfuzEoqGssZSQWHHDQ/fAVShbowAw0P8o=";
  };
  sqlite = fetchurl {
    url = "https://www.sqlite.org/2026/sqlite-amalgamation-3540000.zip";
    hash = "sha256-aOkTsP6OxrTl85HFlKKIcohOgNbNBCoeUMlXvka1qk0=";
  };
  sbase = fetchurl {
    url = "https://dl.suckless.org/sbase/sbase-0.1.tar.gz";
    hash = "sha256-hva7Z7zH3zuno/Edpy6uss9Ywj6aNafbzTFjldk0xjQ=";
  };
  buildSbase = ''
    tar xf ${sbase}
    s=sbase-0.1
    # Both 224-bit tools ask their parent algorithm for 32 bytes. Keep
    # those bytes in a temporary and export only the declared digest.
    substituteInPlace $s/libutil/sha224.c --replace-fail 'sha256_sum_n(ctx, md, 8);' 'sha256_sum_n(ctx, md, 7);'
    substituteInPlace $s/libutil/sha512-224.c --replace-fail 'sha512_sum_n(ctx, md, 4);' \
      'uint8_t full[32]; sha512_sum_n(ctx, full, 4); for (int i = 0; i < SHA512_224_DIGEST_LENGTH; ++i) md[i] = full[i];'
    # Give qsort a comparator with its actual prototype.
    substituteInPlace $s/sort.c --replace-fail 'slinecmp(struct line *a, struct line *b)
    {' 'slinecmp(const void *aa, const void *bb)
    {
        struct line *a = (void *)aa, *b = (void *)bb;'
    build_sbase() {
      local bin=$1
      shift
      mkdir -p "$bin"
      local -a util=("$@" -O3 -I$s $s/libutil/eprintf.c)
      for tool in basename dirname pwd readlink rev cksum; do
        FTLC_VERIFY_IR=1 "''${util[@]}" "$s/$tool.c" $s/libutil/fshut.c -o "$bin/$tool"
      done
      for tool in link unlink rmdir ln true false yes sync time flock setsid chroot nohup; do
        FTLC_VERIFY_IR=1 "''${util[@]}" "$s/$tool.c" -o "$bin/$tool"
      done
      for tool in test sleep kill cal touch; do
        FTLC_VERIFY_IR=1 "''${util[@]}" "$s/$tool.c" $s/libutil/{strtonum,fshut}.c -o "$bin/$tool"
      done
      for tool in md5 sha1 sha224 sha256 sha384 sha512 sha512-224 sha512-256; do
        local -a hash=($s/libutil/{crypt,fshut}.c "$s/libutil/$tool.c")
        case $tool in
          sha224) hash+=($s/libutil/sha256.c);;
          sha384|sha512-*) hash+=($s/libutil/sha512.c);;
        esac
        FTLC_VERIFY_IR=1 "''${util[@]}" "$s/''${tool}sum.c" "''${hash[@]}" -o "$bin/''${tool}sum"
      done
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/which.c $s/libutil/ealloc.c -o "$bin/which"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/uname.c $s/libutil/{fshut,putword}.c -o "$bin/uname"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/mknod.c $s/libutil/{strtonum,mode}.c -o "$bin/mknod"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/xargs.c $s/libutil/{ealloc,strtonum,fshut,strnsubst,strlcpy}.c -o "$bin/xargs"
      local -a rec=($s/libutil/{recurse,ealloc,strlcpy}.c)
      local -a copy=($s/libutil/{cp,enmasse,concat,strlcat,fnck,writeall}.c)
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/cp.c "''${copy[@]}" $s/libutil/{strlcpy,fshut}.c -o "$bin/cp"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/mv.c "''${copy[@]}" "''${rec[@]}" $s/libutil/rm.c -o "$bin/mv"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/rm.c "''${rec[@]}" $s/libutil/rm.c -o "$bin/rm"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/chmod.c "''${rec[@]}" $s/libutil/mode.c -o "$bin/chmod"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/du.c "''${rec[@]}" $s/libutil/{strtonum,fshut,human}.c -o "$bin/du"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/mktemp.c $s/libutil/{strlcat,strlcpy,fshut}.c -o "$bin/mktemp"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/sponge.c $s/libutil/{concat,writeall}.c -o "$bin/sponge"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/dd.c $s/libutil/{strtonum,ealloc}.c -o "$bin/dd"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/od.c $s/libutil/{ealloc,parseoffset,strtonum,fshut}.c -o "$bin/od"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/uniq.c $s/libutil/{ealloc,strtonum,fshut}.c -o "$bin/uniq"
      FTLC_VERIFY_IR=1 "''${util[@]}" $s/uudecode.c $s/libutil/{mode,fshut}.c -o "$bin/uudecode"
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
      FTLC_VERIFY_IR=1 "''${utf[@]}" $s/fold.c $s/libutil/strtonum.c $s/libutf/isblankrune.c -o "$bin/fold"
      FTLC_VERIFY_IR=1 "''${utf[@]}" $s/strings.c $s/libutil/{ealloc,strtonum}.c $s/libutf/{runetype,isprintrune,iscntrlrune}.c -o "$bin/strings"
      for tool in expand unexpand; do
        FTLC_VERIFY_IR=1 "''${utf[@]}" "$s/$tool.c" $s/libutil/{ealloc,strtonum,strsep}.c -o "$bin/$tool"
      done
      utf+=($s/libutil/unescape.c $s/libutf/{utf,utftorunestr}.c)
      FTLC_VERIFY_IR=1 "''${utf[@]}" $s/printf.c $s/libutil/{ealloc,estrtod,strtonum}.c -o "$bin/printf"
      for tool in cut join; do
        FTLC_VERIFY_IR=1 "''${utf[@]}" "$s/$tool.c" $s/libutil/{memmem,strtonum}.c -o "$bin/$tool"
      done
      FTLC_VERIFY_IR=1 "''${utf[@]}" $s/sort.c $s/libutil/{ealloc,getlines,linecmp,memmem}.c \
        $s/libutf/{runetype,is*rune,lowerrune}.c -o "$bin/sort"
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
    passthru.lua = runCommand "ftlc-ptr-lua-${lua5_4.version}" { } ''
      export FTLC_NOCACHE=1 FTLC_VERIFY_IR=1
      tar xf ${lua5_4.src}
      tar xf ${luaTests}
      cd lua-${lua5_4.version}
      mkdir -p "$out/bin" "$out/libexec/native"
      sources=(
        -O3
        src/lapi.c src/lcode.c src/lctype.c src/ldebug.c src/ldo.c src/ldump.c
        src/lfunc.c src/lgc.c src/llex.c src/lmem.c src/lobject.c src/lopcodes.c
        src/lparser.c src/lstate.c src/lstring.c src/ltable.c src/ltm.c src/lundump.c
        src/lvm.c src/lzio.c src/lauxlib.c src/lbaselib.c src/lcorolib.c src/ldblib.c
        src/liolib.c src/lmathlib.c src/loadlib.c src/loslib.c src/lstrlib.c
        src/ltablib.c src/lutf8lib.c src/linit.c src/lua.c
      )
      ${ftlc}/bin/ftlc "''${sources[@]}" -o "$out/libexec/native/lua"
      patch -p1 < ${./lua.patch}
      ${final.finalPackage}/bin/ftlc --pizlo-stack "''${sources[@]}" -o "$out/bin/lua"
      for kind in native checked; do
        dir="../tests-$kind"
        cp -R "../lua-${lua5_4.version}-tests" "$dir"
        chmod -R u+w "$dir"
        bin="$out/libexec/native/lua"
        if [ "$kind" = checked ]; then bin="$out/bin/lua"; fi
        (cd "$dir" && "$bin" -e"_port=true" all.lua) > "../$kind.log"
        grep -Fx 'final OK !!!' "../$kind.log"
      done
      install -Dm644 -t "$out/share/licenses/lua" doc/readme.html src/lua.h
      echo 'Filnix heap-allocates parser BlockCnt nodes and stores FuncState frames in luaY_parser.' \
        > "$out/share/licenses/lua/changes"
      cp -r ${ftlc}/share/licenses/ftlc "$out/share/licenses/"
    '';
    passthru.sqlite = runCommand "ftlc-ptr-sqlite-3.54.0" { } ''
      export FTLC_NOCACHE=1 FTLC_VERIFY_IR=1
      ${unzip}/bin/unzip -q ${sqlite}
      cd sqlite-amalgamation-3540000
      mkdir -p "$out/bin" "$out/libexec/native"
      sources=(-O3 -I. -DSQLITE_THREADSAFE=0 -DSQLITE_DISABLE_INTRINSIC -DSQLITE_MAX_MMAP_SIZE=0
               -DSQLITE_OMIT_WAL -DSQLITE_OMIT_LOAD_EXTENSION sqlite3.c ${./query.c})
      ${ftlc}/bin/ftlc "''${sources[@]}" -o "$out/libexec/native/query"
      patch -p1 < ${./sqlite.patch}
      ${final.finalPackage}/bin/ftlc --pizlo-stack "''${sources[@]}" -o "$out/bin/query"
      sql="CREATE TABLE t(id INTEGER PRIMARY KEY, name TEXT);
           BEGIN; INSERT INTO t VALUES(1,'abc'),(2,'ghi'),(3,'def'); COMMIT;
           BEGIN; DELETE FROM t; ROLLBACK;
           SELECT id,name FROM t ORDER BY name;
           WITH RECURSIVE x(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM x WHERE i<10000)
             SELECT sum(i) FROM x;
           SELECT sum(column1) FROM (VALUES(1e16),(1.0),(-1e16));"
      "$out/libexec/native/query" "$sql" > native
      "$out/bin/query" "$sql" > checked
      cmp native checked
      printf '1|abc\n3|def\n2|ghi\n50005000\n1.0\n' | cmp - checked
      if "$out/bin/query" 'SELECT * FROM missing' 2> error; then exit 1; fi
      grep -Fx 'no such table: missing' error
      mkdir -p "$out/share/licenses"
      cp -r ${ftlc}/share/licenses/ftlc "$out/share/licenses/"
    '';
    passthru.zstd = runCommand "ftlc-ptr-zstd-${zstd.version}" { } ''
      export FTLC_NOCACHE=1 FTLC_VERIFY_IR=1
      cp -R ${zstd.src}/. .
      chmod -R u+w lib
      # The portable match finder uses a C conditional. The CPU probe
      # reports no optional features rather than executing inline assembly.
      substituteInPlace lib/compress/zstd_compress_internal.h \
        --replace-fail '#if defined(__GNUC__) && defined(__x86_64__)' '#if 0'
      substituteInPlace lib/common/cpu.h \
        --replace-fail '#elif defined(__x86_64__) || defined(_M_X64) || defined(__i386__)' '#elif 0'
      mkdir -p "$out/bin" "$out/libexec/native"
      sources=(-O3 -DNO_PREFETCH -DZSTD_NO_INTRINSICS -DDYNAMIC_BMI2=0 -DZSTD_DISABLE_ASM -DZSTD_TRACE=0
               -Ilib -Ilib/common lib/{common,compress,decompress}/*.c)
      for tool in streaming_compression streaming_decompression; do
        ${ftlc}/bin/ftlc "''${sources[@]}" examples/$tool.c -o "$out/libexec/native/$tool"
        ${final.finalPackage}/bin/ftlc --pizlo-stack "''${sources[@]}" examples/$tool.c -o "$out/bin/$tool"
      done
      cat lib/{common,compress,decompress}/*.c > input
      "$out/libexec/native/streaming_compression" input
      mv input.zst native.zst
      "$out/bin/streaming_compression" input
      cmp native.zst input.zst
      "$out/bin/streaming_decompression" native.zst | cmp - input
      ${zstd}/bin/zstd -dc input.zst | cmp - input
      install -Dm644 -t "$out/share/licenses/zstd" LICENSE
      cp -r ${ftlc}/share/licenses/ftlc "$out/share/licenses/"
    '';
    passthru.zlib = runCommand "ftlc-ptr-zlib-${zlib.version}" { } ''
      export FTLC_NOCACHE=1 FTLC_VERIFY_IR=1
      tar xf ${zlib.src}
      cd zlib-${zlib.version}
      mkdir -p "$out/bin" "$out/libexec/native"
      sources=(-O3 -I. adler32.c compress.c crc32.c deflate.c gz*.c inf*.c trees.c uncompr.c zutil.c)
      ${ftlc}/bin/ftlc "''${sources[@]}" test/minigzip.c -o "$out/libexec/native/minigzip"
      # At 8 KiB zlib starts borrowing the buffer through a heap stream.
      substitute test/minigzip.c checked.c --replace-fail 'local char buf[BUFLEN];' 'static char buf[BUFLEN];'
      ${final.finalPackage}/bin/ftlc --pizlo-stack "''${sources[@]}" checked.c -o "$out/bin/minigzip"
      cat *.c > input
      "$out/libexec/native/minigzip" < input > native.gz
      "$out/bin/minigzip" < input > checked.gz
      cmp native.gz checked.gz
      "$out/bin/minigzip" -d < native.gz | cmp - input
      gzip -dc checked.gz | cmp - input
      install -Dm644 -t "$out/share/licenses/zlib" LICENSE
      echo 'Filnix gives the two minigzip buffers static storage.' > "$out/share/licenses/zlib/changes"
      cp -r ${ftlc}/share/licenses/ftlc "$out/share/licenses/"
    '';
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
      export TZ=UTC
      mkdir -p tree/sub
      echo content > tree/sub/file
      for dir in bin libexec/native; do
        bin="$out/$dir"
        "$bin/cp" -R tree copy
        "$bin/mv" copy moved
        "$bin/chmod" -R 700 moved
        test "$(stat -c %a moved/sub/file)" = 700
        cmp tree/sub/file moved/sub/file
        "$bin/du" -a moved | grep -q 'moved/sub/file'
        "$bin/rm" -r moved
        test ! -e moved
        "$bin/mknod" fifo p
        test -p fifo
        rm fifo
        printf 'one two three\n' | "$bin/xargs" -n 2 "$bin/echo" > groups
        printf 'one two\nthree\n' | cmp - groups
        test "$("$bin/flock" lock "$bin/uname" -s)" = Linux
        "$out/$dir/cal" 2 2024 > calendar
        grep -q 29 calendar
        "$out/$dir/touch" -t 202402291234.56 stamp
        test "$(stat -c %Y stamp)" = 1709210096
        "$out/$dir/touch" -T 42 stamp
        test "$(stat -c %Y stamp)" = 42
        rm stamp
        mv calendar "$(basename "$dir").cal"
      done
      cmp bin.cal native.cal
      install -Dm644 -t "$out/share/licenses/sbase" $s/LICENSE $s/libutil/{strtonum,strlcpy,strlcat,memmem,strsep,reallocarray}.c \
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
      for opt in -O0 -O1 -O2 -O3; do
        for flag in --pizlo-stack --pizlo-stress; do
          mode=$flag checked ${./jumps.c} stale-global stale-heap stale-borrowed-jump \
            stale-borrowed-read stale-borrowed-write unwound-borrowed unwound-global \
            uninitialized corrupted-serial corrupted-padding copied-buf overwritten-outer \
            freed-buf short-buf readonly-buf misaligned-buf free-borrowed realloc-borrowed \
            freed-across-jump volatile-oob volatile-shadow-clear borrowed-local-escape
        done
      done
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
            stack-escape empty freed-alias reused-address loop-end loop-short loop-readonly loop-free loop-cast \
            reused-register loop-reuse
        done
        mode=--pizlo-stress checked ${./libc.c} old-realloc interior-realloc unterminated freed-string \
          read-past read-only write-past compare-right compare-left short-read no-shadow \
          strcpy-overrun memchr-overrun freed-duplicate truncated-slot unterminated-number \
          short-endptr forged-endptr readonly-endptr errno-past stack-endptr message-write message-end unknown-write
        test "$(cat output)" = atcat
        PZ_TEST=Abc mode=--pizlo-stress checked ${./posix.c} env-before env-end env-write env-name \
          link-target cwd-size stat-size clock-readonly pipe-size wait-size readlink-size fdopen-mode \
          case-end time-size readlink-shadow missing-fcntl temp-readonly temp-name statat-size symlinkat-target \
          forged-handler short-setvbuf bad-setbuf
        mode=--pizlo-stress checked ${./directories.c} opaque forged wrong-handle entry-write closed-entry \
          closed-handle short-read short-write missing-mode unterminated-vector bad-element bad-env
        TZ=UTC mode=--pizlo-stress checked ${./calendar.c} short-time short-tm zone-write zone-end \
          bad-zone short-format locale-write locale-end short-stamp short-sleep short-clock bad-locale
        mode=--pizlo-stress checked ${./streams.c} partial-element read-past product-overflow \
          read-only bad-stream null-stream sprintf-overrun snprintf-overrun terminator \
          unterminated-path unterminated-mode bad-fgets inflated-capacity string-past stat-short stat-readonly \
          bad-freopen short-tmpnam bad-frexp bad-system
        mode=--pizlo-stress checked ${./varargs.c} string-past forged-string exhausted empty \
          unterminated-format open-path missing-mode perror-string remove-path scan-terminator \
          scan-width scan-readonly scan-source scan-forged scan-shadow fixed-call variadic-call erased-call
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
      ./true
      status=0; ./false || status=$?; test "$status" = 1
      ./sleep 0
      test "$(./kill -l 15)" = TERM
      test "$(PATH=. ./which cat)" = ./cat
      tmp=$(./mktemp -d dir.XXXXXX)
      ./test -d "$tmp"
      ./ln bytes "$tmp"
      ./ln -sf ../bytes "$tmp/bytes"
      ./test -L "$tmp/bytes"
      ./sponge copy < "$tmp/bytes"
      cmp bytes copy
      ./dd if=copy bs=2 count=1 2>error | cmp - <(head -c2 bytes)
      ./od -An -tx1 bytes | xargs | grep -Fx '61 0 62 ff'
      ./printf '%s:%d\n' cat 42 | ./cut -d: -f2 | grep -Fx 42
      printf 'c\na\nc\n' | ./sort | ./uniq -c > output
      printf '      1 a\n      2 c\n' | cmp - output
      printf 'a 1\nb 2\n' > join-left
      printf 'b 3\n' | ./join join-left - | grep -Fx 'b 2 3'
      printf 'aλ猫\n' | ./rev | grep -Fx '猫λa'
      printf 'abcde\n' | ./fold -w 3 > output
      printf 'abc\nde\n' | cmp - output
      printf 'xy\0four\0' | ./strings | grep -Fx four
      printf 'abc\n' | ./cksum | grep -Fx '1112837078 4'
      for tool in md5 sha1 sha224 sha256 sha384 sha512; do
        "./''${tool}sum" bytes > output
        "''${tool}sum" bytes | cmp - output
      done
      printf abc | ./sha512-224sum | grep -Fx '4634270f707b6a54daae7530460842e20e37ed265ceee9a43e8924aa  <stdin>'
      printf abc | ./sha512-256sum | grep -Fx '53048e2681941ef99b2e29b76b4c7dabe4c2d0c634fc6d46e0e2f13107e7af23  <stdin>'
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
      ./uudecode -m -o decoded output
      cmp bytes decoded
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
        'int main(void) { return __pz_start(0, 0, 0) != 0; }' \
        'long __pz_target(void *p, void *d) { return 3; } int main(void) { return 0; }' \
        'int main(void) { long (*f)(void *, void *) = __pz_target; return f(0, 0); }' \
        'int main(void) { return __pz_target(0, 0); }' \
        'int main(void) { return __pz_collect(0); }' \
        '#include <setjmp.h>
int main(void) { sigjmp_buf b; return sigsetjmp(b, 0); }'; do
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
