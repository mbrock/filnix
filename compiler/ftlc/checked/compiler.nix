# This build lets FTLC insert capability checks before native optimization.
{
  bzip2,
  fetchurl,
  filcc-staging,
  ftlc,
  lua5_4,
  lz4,
  runCommand,
  stdenv,
  unzip,
  zlib,
  zstd,
}:
let
  yoloLib = "${filcc-staging.components.yolo-glibc}/lib";
  pizloLib = "${filcc-staging.components.libpizlo}/lib";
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
      local link_small="" link_fugc="" link_cmd="" objdir=""
      if [ "$1" = "--dual" ]; then
        link_cmd=$2
        link_small=$3
        link_fugc=$4
        shift 4
        objdir=$(mktemp -d)
        mkdir -p "$link_small" "$link_fugc"
      else
        mkdir -p "$bin"
      fi
      emit_tool() {
        local name=$1
        shift
        if [ -n "$objdir" ]; then
          FTLC_VERIFY_IR=1 "$@" -o "$objdir/$name.o"
          "$link_cmd" small "$objdir/$name.o" "$link_small/$name"
          "$link_cmd" fugc "$objdir/$name.o" "$link_fugc/$name"
        else
          FTLC_VERIFY_IR=1 "$@" -o "$bin/$name"
        fi
      }
      local -a util=("$@" -O3 -I$s $s/libutil/eprintf.c)
      for tool in basename dirname pwd readlink rev cksum; do
        emit_tool "$tool" "''${util[@]}" "$s/$tool.c" $s/libutil/fshut.c
      done
      for tool in link unlink rmdir ln true false yes sync time flock setsid chroot nohup; do
        emit_tool "$tool" "''${util[@]}" "$s/$tool.c"
      done
      for tool in test sleep kill cal touch; do
        emit_tool "$tool" "''${util[@]}" "$s/$tool.c" $s/libutil/{strtonum,fshut}.c
      done
      for tool in md5 sha1 sha224 sha256 sha384 sha512 sha512-224 sha512-256; do
        local -a hash=($s/libutil/{crypt,fshut}.c "$s/libutil/$tool.c")
        case $tool in
          sha224) hash+=($s/libutil/sha256.c);;
          sha384|sha512-*) hash+=($s/libutil/sha512.c);;
        esac
        emit_tool "''${tool}sum" "''${util[@]}" "$s/''${tool}sum.c" "''${hash[@]}"
      done
      emit_tool which "''${util[@]}" $s/which.c $s/libutil/ealloc.c
      emit_tool uname "''${util[@]}" $s/uname.c $s/libutil/{fshut,putword}.c
      emit_tool mknod "''${util[@]}" $s/mknod.c $s/libutil/{strtonum,mode}.c
      emit_tool xargs "''${util[@]}" $s/xargs.c $s/libutil/{ealloc,strtonum,fshut,strnsubst,strlcpy}.c
      local -a rec=($s/libutil/{recurse,ealloc,strlcpy}.c)
      local -a copy=($s/libutil/{cp,enmasse,concat,strlcat,fnck,writeall}.c)
      emit_tool cp "''${util[@]}" $s/cp.c "''${copy[@]}" $s/libutil/{strlcpy,fshut}.c
      emit_tool mv "''${util[@]}" $s/mv.c "''${copy[@]}" "''${rec[@]}" $s/libutil/rm.c
      emit_tool rm "''${util[@]}" $s/rm.c "''${rec[@]}" $s/libutil/rm.c
      emit_tool chmod "''${util[@]}" $s/chmod.c "''${rec[@]}" $s/libutil/mode.c
      emit_tool du "''${util[@]}" $s/du.c "''${rec[@]}" $s/libutil/{strtonum,fshut,human}.c
      emit_tool mktemp "''${util[@]}" $s/mktemp.c $s/libutil/{strlcat,strlcpy,fshut}.c
      emit_tool sponge "''${util[@]}" $s/sponge.c $s/libutil/{concat,writeall}.c
      emit_tool dd "''${util[@]}" $s/dd.c $s/libutil/{strtonum,ealloc}.c
      emit_tool od "''${util[@]}" $s/od.c $s/libutil/{ealloc,parseoffset,strtonum,fshut}.c
      emit_tool uniq "''${util[@]}" $s/uniq.c $s/libutil/{ealloc,strtonum,fshut}.c
      emit_tool uudecode "''${util[@]}" $s/uudecode.c $s/libutil/{mode,fshut}.c
      emit_tool mkdir "''${util[@]}" $s/mkdir.c $s/libutil/{mode,mkdirp,strlcpy}.c
      emit_tool mkfifo "''${util[@]}" $s/mkfifo.c $s/libutil/mode.c
      emit_tool tee "''${util[@]}" $s/tee.c $s/libutil/{ealloc,writeall}.c
      emit_tool cat "''${util[@]}" $s/cat.c $s/libutil/{concat,writeall}.c
      emit_tool echo "''${util[@]}" $s/echo.c $s/libutil/{putword,fshut}.c
      emit_tool cmp "''${util[@]}" $s/cmp.c $s/libutil/fshut.c
      emit_tool comm "''${util[@]}" $s/comm.c $s/libutil/{linecmp,fshut}.c
      emit_tool tsort "''${util[@]}" $s/tsort.c $s/libutil/{ealloc,fshut}.c
      emit_tool head "''${util[@]}" $s/head.c $s/libutil/{strtonum,fshut}.c
      emit_tool seq "''${util[@]}" $s/seq.c $s/libutil/{strtonum,estrtod,fshut}.c
      emit_tool split "''${util[@]}" $s/split.c $s/libutil/{strtonum,parseoffset,strlcpy,fshut}.c
      emit_tool tail "''${util[@]}" $s/tail.c $s/libutil/{concat,writeall,ealloc,strtonum}.c $s/libutf/rune.c
      emit_tool uuencode "''${util[@]}" $s/uuencode.c $s/libutil/fshut.c
      local -a utf=("''${util[@]}" $s/libutil/fshut.c $s/libutf/{fgetrune,rune}.c)
      emit_tool wc "''${utf[@]}" $s/wc.c $s/libutf/{runetype,isspacerune}.c
      utf+=($s/libutf/fputrune.c $s/libutil/reallocarray.c)
      emit_tool fold "''${utf[@]}" $s/fold.c $s/libutil/strtonum.c $s/libutf/isblankrune.c
      emit_tool strings "''${utf[@]}" $s/strings.c $s/libutil/{ealloc,strtonum}.c $s/libutf/{runetype,isprintrune,iscntrlrune}.c
      for tool in expand unexpand; do
        emit_tool "$tool" "''${utf[@]}" "$s/$tool.c" $s/libutil/{ealloc,strtonum,strsep}.c
      done
      utf+=($s/libutil/unescape.c $s/libutf/{utf,utftorunestr}.c)
      emit_tool printf "''${utf[@]}" $s/printf.c $s/libutil/{ealloc,estrtod,strtonum}.c
      for tool in cut join; do
        emit_tool "$tool" "''${utf[@]}" "$s/$tool.c" $s/libutil/{memmem,strtonum}.c
      done
      emit_tool sort "''${utf[@]}" $s/sort.c $s/libutil/{ealloc,getlines,linecmp,memmem}.c \
        $s/libutf/{runetype,is*rune,lowerrune}.c
      emit_tool paste "''${utf[@]}" $s/paste.c
      emit_tool tr "''${utf[@]}" $s/tr.c $s/libutf/{runetype,is*rune,upperrune,lowerrune}.c
      if [ -n "$objdir" ]; then rm -rf "$objdir"; fi
    }
  '';
in
ftlc.overrideAttrs (
  final: _: {
    pname = "ftlc-ptr";
    patches = [
      ./ptr.patch
      ./cxx.patch
      ./libc.patch
    ];
    dontPatchELF = true;
    dontStrip = true;
    passthru.boxes =
      runCommand "ftlc-ptr-boxes" { nativeBuildInputs = [ stdenv.cc ]; }
        ''
          mkdir -p "$out/bin"
          $CC -O2 -fPIC -include ${./fugc_rt.c} -c ${./boxes.c} -o boxes.o
          ${stdenv.cc.bintools.bintools_bin}/bin/ld -pie --eh-frame-hdr \
            -dynamic-linker ${yoloLib}/ld-fil1-x86_64.so \
            -rpath ${pizloLib}:${yoloLib} -L ${pizloLib} -L ${yoloLib} \
            ${yoloLib}/Scrt1.o ${yoloLib}/crti.o boxes.o -lpizlo -lyoloc -lyolom \
            ${yoloLib}/crtn.o -o "$out/bin/boxes"
          FUGC_VERIFY=1 FUGC_SCRIBBLE=1 timeout 30 "$out/bin/boxes"
        '';
    passthru.lua = runCommand "ftlc-ptr-lua-${lua5_4.version}" { } ''
      export FTLC_NOCACHE=1 FTLC_VERIFY_IR=1
      tar xf ${lua5_4.src}
      tar xf ${luaTests}
      cd lua-${lua5_4.version}
      mkdir -p "$out/bin" "$out/libexec/native" "$out/libexec/small" "$out/libexec/fugc"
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
      ${final.finalPackage}/bin/ftlc --pizlo-stack "''${sources[@]}" -o "$out/bin/lua"
      ${final.finalPackage}/bin/ftlc --pizlo-object "''${sources[@]}" -o lua.o
      ${final.finalPackage}/bin/ftlc-ptr-link small lua.o "$out/libexec/small/lua"
      ${final.finalPackage}/bin/ftlc-ptr-link fugc lua.o "$out/libexec/fugc/lua"
      for kind in native checked small fugc; do
        dir="../tests-$kind"
        cp -R "../lua-${lua5_4.version}-tests" "$dir"
        chmod -R u+w "$dir"
        case $kind in
          native)  bin="$out/libexec/native/lua" ;;
          checked) bin="$out/bin/lua" ;;
          small)   bin="$out/libexec/small/lua" ;;
          fugc)    bin="$out/libexec/fugc/lua" ;;
        esac
        if [ "$kind" = fugc ]; then
          (cd "$dir" && FUGC_VERIFY=1 "$bin" -e"_port=true" all.lua) > "../$kind.log"
        else
          (cd "$dir" && "$bin" -e"_port=true" all.lua) > "../$kind.log"
        fi
        grep -Fx 'final OK !!!' "../$kind.log"
      done
      install -Dm644 -t "$out/share/licenses/lua" doc/readme.html src/lua.h
      cp -r ${ftlc}/share/licenses/ftlc "$out/share/licenses/"
    '';
    passthru.sqlite = runCommand "ftlc-ptr-sqlite-3.54.0" { } ''
      export FTLC_NOCACHE=1 FTLC_VERIFY_IR=1
      ${unzip}/bin/unzip -q ${sqlite}
      cd sqlite-amalgamation-3540000
      mkdir -p "$out/bin" "$out/libexec/native" "$out/libexec/small" "$out/libexec/fugc"
      common=(-O3 -I. -DSQLITE_DISABLE_INTRINSIC -DSQLITE_MAX_MMAP_SIZE=0
              -DSQLITE_OMIT_WAL -DSQLITE_OMIT_LOAD_EXTENSION sqlite3.c)
      sources=("''${common[@]}" -DSQLITE_THREADSAFE=0 ${./query.c})
      threaded=("''${common[@]}" -DSQLITE_THREADSAFE=1 ${./threaded-query.c})
      ${ftlc}/bin/ftlc "''${sources[@]}" -o "$out/libexec/native/query"
      ${ftlc}/bin/ftlc "''${threaded[@]}" -o "$out/libexec/native/threaded-query"
      patch -p1 < ${./sqlite.patch}
      ${final.finalPackage}/bin/ftlc --pizlo-object "''${threaded[@]}" -o threaded.o
      ${final.finalPackage}/bin/ftlc-ptr-link fugc threaded.o "$out/libexec/fugc/threaded-query"
      for mode in "" independent; do
        timeout 60 "$out/libexec/native/threaded-query" $mode > plain-threads
        FUGC_VERIFY=1 FUGC_SCRIBBLE=1 timeout 60 "$out/libexec/fugc/threaded-query" $mode > checked-threads
        grep -Fx 40000 plain-threads
        cmp plain-threads checked-threads
      done
      ${final.finalPackage}/bin/ftlc --pizlo-stack "''${sources[@]}" -o "$out/bin/query"
      ${final.finalPackage}/bin/ftlc --pizlo-object "''${sources[@]}" -o query.o
      ${final.finalPackage}/bin/ftlc-ptr-link small query.o "$out/libexec/small/query"
      ${final.finalPackage}/bin/ftlc-ptr-link fugc query.o "$out/libexec/fugc/query"
      sql="CREATE TABLE t(id INTEGER PRIMARY KEY, name TEXT);
           BEGIN; INSERT INTO t VALUES(1,'abc'),(2,'ghi'),(3,'def'); COMMIT;
           BEGIN; DELETE FROM t; ROLLBACK;
           SELECT id,name FROM t ORDER BY name;
           WITH RECURSIVE x(i) AS (VALUES(1) UNION ALL SELECT i+1 FROM x WHERE i<10000)
             SELECT sum(i) FROM x;
           SELECT sum(column1) FROM (VALUES(1e16),(1.0),(-1e16));
           CREATE TABLE g(k INT);
           INSERT INTO g VALUES(1),(2),(1);
           SELECT k, count(*) c FROM g GROUP BY k ORDER BY c DESC LIMIT 5;"
      "$out/libexec/native/query" "$sql" > native
      "$out/bin/query" "$sql" > checked
      "$out/libexec/small/query" "$sql" > small
      FUGC_VERIFY=1 FUGC_SCRIBBLE=1 "$out/libexec/fugc/query" "$sql" > fugc
      cmp native checked
      cmp native small
      cmp native fugc
      printf '1|abc\n3|def\n2|ghi\n50005000\n1.0\n1|2\n2|1\n' | cmp - checked
      for bin in "$out/bin/query" "$out/libexec/small/query" "$out/libexec/fugc/query"; do
        if "$bin" 'SELECT * FROM missing' 2> error; then exit 1; fi
        grep -Fx 'no such table: missing' error
      done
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
      mkdir -p "$out/bin" "$out/libexec/native" "$out/libexec/small" "$out/libexec/fugc"
      sources=(-O3 -DNO_PREFETCH -DZSTD_NO_INTRINSICS -DDYNAMIC_BMI2=0 -DZSTD_DISABLE_ASM -DZSTD_TRACE=0
               -Ilib -Ilib/common lib/{common,compress,decompress}/*.c)
      for tool in streaming_compression streaming_decompression; do
        ${ftlc}/bin/ftlc "''${sources[@]}" examples/$tool.c -o "$out/libexec/native/$tool"
        ${final.finalPackage}/bin/ftlc --pizlo-stack "''${sources[@]}" examples/$tool.c -o "$out/bin/$tool"
        ${final.finalPackage}/bin/ftlc --pizlo-object "''${sources[@]}" examples/$tool.c -o "$tool.o"
        ${final.finalPackage}/bin/ftlc-ptr-link small "$tool.o" "$out/libexec/small/$tool"
        ${final.finalPackage}/bin/ftlc-ptr-link fugc "$tool.o" "$out/libexec/fugc/$tool"
      done
      cat lib/{common,compress,decompress}/*.c > input
      "$out/libexec/native/streaming_compression" input
      mv input.zst native.zst
      for kind in checked small fugc; do
        case $kind in
          checked) dir="$out/bin" ;;
          small)   dir="$out/libexec/small" ;;
          fugc)    dir="$out/libexec/fugc" ;;
        esac
        if [ "$kind" = fugc ]; then
          FUGC_VERIFY=1 "$dir/streaming_compression" input
          cmp native.zst input.zst
          FUGC_VERIFY=1 "$dir/streaming_decompression" native.zst | cmp - input
        else
          "$dir/streaming_compression" input
          cmp native.zst input.zst
          "$dir/streaming_decompression" native.zst | cmp - input
        fi
        rm -f input.zst
      done
      ${zstd}/bin/zstd -dc native.zst | cmp - input
      install -Dm644 -t "$out/share/licenses/zstd" LICENSE
      cp -r ${ftlc}/share/licenses/ftlc "$out/share/licenses/"
    '';
    passthru.zlib = runCommand "ftlc-ptr-zlib-${zlib.version}" { } ''
      export FTLC_NOCACHE=1 FTLC_VERIFY_IR=1
      tar xf ${zlib.src}
      cd zlib-${zlib.version}
      mkdir -p "$out/bin" "$out/libexec/native" "$out/libexec/small" "$out/libexec/fugc"
      sources=(-O3 -I. adler32.c compress.c crc32.c deflate.c gz*.c inf*.c trees.c uncompr.c zutil.c)
      ${ftlc}/bin/ftlc "''${sources[@]}" test/minigzip.c -o "$out/libexec/native/minigzip"
      ${final.finalPackage}/bin/ftlc --pizlo-stack "''${sources[@]}" test/minigzip.c -o "$out/bin/minigzip"
      ${final.finalPackage}/bin/ftlc --pizlo-object "''${sources[@]}" test/minigzip.c -o minigzip.o
      ${final.finalPackage}/bin/ftlc-ptr-link small minigzip.o "$out/libexec/small/minigzip"
      ${final.finalPackage}/bin/ftlc-ptr-link fugc minigzip.o "$out/libexec/fugc/minigzip"
      cat *.c > input
      "$out/libexec/native/minigzip" < input > native.gz
      for kind in checked small fugc; do
        case $kind in
          checked) bin="$out/bin/minigzip" ;;
          small)   bin="$out/libexec/small/minigzip" ;;
          fugc)    bin="$out/libexec/fugc/minigzip" ;;
        esac
        if [ "$kind" = fugc ]; then
          FUGC_VERIFY=1 FUGC_SCRIBBLE=1 "$bin" < input > "$kind.gz"
          cmp native.gz "$kind.gz"
          FUGC_VERIFY=1 FUGC_SCRIBBLE=1 "$bin" -d < native.gz | cmp - input
        else
          "$bin" < input > "$kind.gz"
          cmp native.gz "$kind.gz"
          "$bin" -d < native.gz | cmp - input
        fi
      done
      gzip -dc fugc.gz | cmp - input
      install -Dm644 -t "$out/share/licenses/zlib" LICENSE
      cp -r ${ftlc}/share/licenses/ftlc "$out/share/licenses/"
    '';
    passthru.bzip2 = runCommand "ftlc-ptr-bzip2-${bzip2.version}" { } ''
      export FTLC_NOCACHE=1 FTLC_VERIFY_IR=1
      tar xf ${bzip2.src}
      cd bzip2-${bzip2.version}
      mkdir -p "$out/bin" "$out/libexec/native" "$out/libexec/small" "$out/libexec/fugc"
      sources=(-O3 blocksort.c huffman.c crctable.c randtable.c compress.c decompress.c bzlib.c)
      ${ftlc}/bin/ftlc "''${sources[@]}" bzip2.c -o "$out/libexec/native/bzip2"
      ${final.finalPackage}/bin/ftlc --pizlo-stack "''${sources[@]}" bzip2.c -o "$out/bin/bzip2"
      ${final.finalPackage}/bin/ftlc --pizlo-stack -O3 bzip2recover.c -o "$out/bin/bzip2recover"
      ${final.finalPackage}/bin/ftlc --pizlo-object "''${sources[@]}" bzip2.c -o bzip2.o
      ${final.finalPackage}/bin/ftlc --pizlo-object -O3 bzip2recover.c -o bzip2recover.o
      for tool in bzip2 bzip2recover; do
        ${final.finalPackage}/bin/ftlc-ptr-link small "$tool.o" "$out/libexec/small/$tool"
        ${final.finalPackage}/bin/ftlc-ptr-link fugc "$tool.o" "$out/libexec/fugc/$tool"
      done
      for i in 1 2 3; do
        for bin in "$out/bin" "$out/libexec/native" "$out/libexec/small" "$out/libexec/fugc"; do
          if [ "$bin" = "$out/libexec/fugc" ]; then
            FUGC_VERIFY=1 "$bin/bzip2" -"$i" < sample$i.ref | cmp - sample$i.bz2
            FUGC_VERIFY=1 "$bin/bzip2" -d < sample$i.bz2 | cmp - sample$i.ref
          else
            "$bin/bzip2" -"$i" < sample$i.ref | cmp - sample$i.bz2
            "$bin/bzip2" -d < sample$i.bz2 | cmp - sample$i.ref
          fi
        done
      done
      for bin in "$out/bin" "$out/libexec/small" "$out/libexec/fugc"; do
        "$bin/bzip2" -ds < sample3.bz2 | cmp - sample3.ref
        rm -f sample1.ref.bz2 rec00001sample1.bz2
        "$bin/bzip2" -1k sample1.ref
        cmp sample1.ref.bz2 sample1.bz2
        "$bin/bzip2recover" sample1.bz2
        "$bin/bzip2" -dc rec00001sample1.bz2 | cmp - sample1.ref
      done
      install -Dm644 -t "$out/share/licenses/bzip2" LICENSE
      cp -r ${ftlc}/share/licenses/ftlc "$out/share/licenses/"
    '';
    passthru.sbase = runCommand "ftlc-ptr-sbase-0.1" { } ''
      export FTLC_NOCACHE=1
      ${buildSbase}
      build_sbase "$out/bin" ${final.finalPackage}/bin/ftlc --pizlo-stack
      build_sbase "$out/libexec/native" ${ftlc}/bin/ftlc
      build_sbase "" --dual ${final.finalPackage}/bin/ftlc-ptr-link "$out/libexec/small" "$out/libexec/fugc" \
        ${final.finalPackage}/bin/ftlc --pizlo-object
      export TZ=UTC
      mkdir -p tree/sub
      echo content > tree/sub/file
      for dir in bin libexec/native libexec/small libexec/fugc; do
        bin="$out/$dir"
        if [ "$dir" = libexec/fugc ]; then export FUGC_VERIFY=1; else unset FUGC_VERIFY; fi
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
        "$bin/cal" 2 2024 > calendar
        grep -q 29 calendar
        "$bin/touch" -t 202402291234.56 stamp
        test "$(stat -c %Y stamp)" = 1709210096
        "$bin/touch" -T 42 stamp
        test "$(stat -c %Y stamp)" = 42
        rm stamp
        mv calendar "$(basename "$dir").cal"
      done
      unset FUGC_VERIFY
      cmp bin.cal native.cal
      cmp small.cal native.cal
      cmp fugc.cal native.cal
      install -Dm644 -t "$out/share/licenses/sbase" $s/LICENSE $s/libutil/{strtonum,strlcpy,strlcat,memmem,strsep,reallocarray}.c \
        $s/libutf/{rune,runetype,utf}.c $s/libutf/runetype.h
      cp -r ${ftlc}/share/licenses/ftlc "$out/share/licenses/"
    '';
    preBuild = ''
      export FTLC_NOCACHE=1
      CXX=${ftlc}/bin/ftlc
      substituteInPlace src/driver/main.cpp --replace-fail 'o.quote_count = u32(o.quote_dirs.size());' \
        'o.quote_count = u32(o.quote_dirs.size()); o.system_dirs.push_back("${./include}");'
      cp ${./pizlo.cpp} src/ir/pizlo.cpp
      cp ${./runtime.c} src/rt/runtime/pizlo.c
      cp ${./cxx.c} src/rt/runtime/pizlo_cxx.c
      printf '%s\n' pizlo.c pizlo_cxx.c >> src/rt/runtime/order.txt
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
                  uninitialized corrupted-serial corrupted-padding forged-int-copy overwritten-outer \
                  freed-buf short-buf readonly-buf misaligned-buf free-borrowed realloc-borrowed \
                  freed-across-jump volatile-oob volatile-shadow-clear borrowed-local-escape \
                  stale-copied-buf freed-collected-across-jump jmp-buf-deref \
                  alloca-oob alloca-zero-deref alloca-free alloca-realloc \
                  alloca-escape-return alloca-escape-longjmp alloca-callee-escape-longjmp \
                  alloca-stack-escape vla-aligned-oob
              done
            done
            for opt in -O0 -O3; do
              checked ${./stack.c} overflow past-end underflow cast oversized
              checked ${./stdfil.c} overrun forged readonly overflow freed free-table
              checked ${./pointers.c}
              mode=--pizlo-stress checked ${./callbacks.c} null-call cast-call data-call signature offset-call \
                code-load indirect-code-load result-end sort-end sort-overflow search-overflow byte-write void-null \
                changed-call search-signature static-search-end forged-exit integer-argument erased-end
              printf 'first\nlast\n' | cmp - output
              test "$(./checked $(seq 1 20))" = last
              checked ${./objects.c} returned-end returned-before global-end string-end readonly \
                escaped-return escaped-store escaped-copy byte-store partial-copy source-end \
                destination-end cast-store global-escape unaligned overlap argv-end argument-end shadowless-copy inline-escape \
                vector-read-end vector-write-end long-double-end remainder-end vector-shadow
              for flag in --pizlo-stack --pizlo-stress; do
                mode=$flag checked ${./heap.c} overrun interior-free double-free stack-free forged-free \
                  stack-escape empty freed-alias reused-address loop-end loop-short loop-readonly loop-free loop-cast \
                  reused-register loop-reuse
              done
              mode=--pizlo-stress checked ${./libc.c} old-realloc interior-realloc unterminated freed-string \
                read-past read-only write-past compare-right compare-left short-read no-shadow \
                strcpy-overrun memchr-overrun freed-duplicate truncated-slot unterminated-number \
                short-endptr forged-endptr readonly-endptr errno-past stack-endptr message-write message-end unknown-write \
                short-zero short-format short-aligned short-stream short-groups short-version short-basename short-wide-needle short-needle
              test "$(cat output)" = atcat
              PZ_TEST=Abc mode=--pizlo-stress checked ${./posix.c} env-before env-end env-write env-name \
                link-target cwd-size stat-size clock-readonly pipe-size wait-size readlink-size fdopen-mode \
                case-end time-size readlink-shadow missing-fcntl temp-readonly temp-name statat-size symlinkat-target \
                forged-handler short-setvbuf bad-setbuf environ-string environ-slot short-tcgetattr short-tcsetattr \
                short-random short-sigset short-winsize-out short-winsize-in missing-ioctl \
                short-prctl short-wchar wide-overflow short-bind short-recv short-poll bad-node short-address \
                short-entropy short-landlock short-sigfillset short-getrandom missing-random-flags short-spawn-actions \
                missing-message-type receive-size-overflow short-reverse-address \
                revoked-mapping short-rule short-path short-attribute short-value short-name short-ipv6 \
                short-user short-interface short-interface-output short-wait-mask
              mode=--pizlo-stress checked ${./directories.c} opaque forged wrong-handle entry-write closed-entry \
                closed-handle short-read short-write missing-mode unterminated-vector bad-element bad-env bad-tell closed-seek \
                short-owner short-watch short-arg short-glob
              TZ=UTC mode=--pizlo-stress checked ${./calendar.c} short-time short-tm zone-write zone-end \
                bad-zone short-format locale-write locale-end short-stamp short-sleep short-clock bad-locale short-ctime \
                short-encoding unterminated-name short-wctomb short-mbtowc-src short-mbtowc-dst short-mblen \
                regex-use-after-free regex-short-match regex-short-buf
              mode=--pizlo-stress checked ${./streams.c} partial-element read-past product-overflow \
                read-only bad-stream null-stream sprintf-overrun snprintf-overrun terminator \
                unterminated-path unterminated-mode bad-fgets inflated-capacity string-past stat-short stat-readonly \
                bad-freopen short-tmpnam bad-frexp short-modf bad-system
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
    postInstall = ''
      mkdir -p "$out/libexec"
      $CC -O2 -fPIC -c ${./small_rt.c} -o "$out/libexec/small_rt.o"
      $CC -O2 -fPIC -c ${./fugc_rt.c} -o "$out/libexec/fugc_rt.o"
      cat > "$out/bin/ftlc-ptr-link" <<EOF
      #!${stdenv.shell}
      set -euo pipefail
      if [ "\$#" -ne 3 ]; then
        echo "usage: ftlc-ptr-link <small|fugc> <input.o> <output>" >&2
        exit 2
      fi
      mode=\$1; obj=\$2; dst=\$3
      case "\$mode" in
        small)
          if [[ \$(${stdenv.cc.bintools.bintools_bin}/bin/nm -u "\$obj") == *__pz_fugc_* ]]; then
            echo 'ftlc-ptr-link: small is single-threaded; link pthread programs with fugc' >&2
            exit 2
          fi
          exec ${stdenv.cc}/bin/cc -pie "$out/libexec/small_rt.o" "\$obj" -o "\$dst"
          ;;
        fugc)
          exec ${stdenv.cc.bintools.bintools_bin}/bin/ld -pie --eh-frame-hdr \
            -dynamic-linker ${yoloLib}/ld-fil1-x86_64.so \
            -rpath ${pizloLib}:${yoloLib} \
            -L ${pizloLib} -L ${yoloLib} \
            ${yoloLib}/Scrt1.o ${yoloLib}/crti.o \
            "$out/libexec/fugc_rt.o" "\$obj" \
            -lpizlo -lyoloc -lyolom \
            ${yoloLib}/crtn.o \
            -o "\$dst"
          ;;
        *)
          echo "ftlc-ptr-link: unknown collector '\$mode' (expected small or fugc)" >&2
          exit 2
          ;;
      esac
      EOF
      chmod +x "$out/bin/ftlc-ptr-link"
    '';
    doInstallCheck = true;
    installCheckPhase = ''
      runHook preInstallCheck
      export FTLC_NOCACHE=1 FTLC_VERIFY_IR=1
      work=$(mktemp -d)
      trap 'rm -rf "$work"' EXIT
      cd "$work"

      # CMake probes the C++ linker even for some C-only builds.
      echo 'int main() { return 0; }' > probe.cpp
      "$out/bin/ftlc" --pizlo-object probe.cpp -o probe.o
      # A nontrivial destructor makes emplace_back use __ftl_vecx_slot.
      cat > vector.cpp <<'EOF'
      #include <vector>
      struct X {
          int x;
          X(int n) : x(n) {}
          ~X() {}
      };
      int main() {
          std::vector<X> v;
          v.emplace_back(42);
          return v[0].x != 42;
      }
      EOF
      "$out/bin/ftlc" --pizlo-object vector.cpp -o vector.o
      echo 'int invoke(int (*fn)(const char *)) { return fn("abc"); }' > invoke.c
      cat > callback.cpp <<'EOF'
      extern "C" int invoke(int (*fn)(const char *));
      static int match(const char *p) { return *p != 'a'; }
      int main() { return invoke(match); }
      EOF
      "$out/bin/ftlc" --pizlo-object invoke.c callback.cpp -o callback.o
      "$out/bin/ftlc" --pizlo-object -O2 ${./containers.cpp} -o containers.o
      for collector in small fugc; do
        "$out/bin/ftlc-ptr-link" "$collector" probe.o probe
        ./probe
        "$out/bin/ftlc-ptr-link" "$collector" vector.o vector
        ./vector
        "$out/bin/ftlc-ptr-link" "$collector" callback.o callback
        ./callback
        "$out/bin/ftlc-ptr-link" "$collector" containers.o containers
        ./containers <<< '42x42!' > result 2>&1
        test "$(cat result)" = 'ABC!D'
        faultArgs=()
        for fault in parse sort count readonly moved; do
          # Each extra argument selects the next fault in containers.cpp.
          faultArgs+=("$fault")
          if ./containers one two three four five six seven eight "''${faultArgs[@]}" > /dev/null 2>&1; then exit 1; else test $? = 132; fi
        done
        if ./containers read three bytes into two bytes of storage <<< '42x42!' > /dev/null 2>&1; then exit 1; else test $? = 132; fi
        if ./containers stale > /dev/null 2>&1; then exit 1; else test $? = 132; fi
        if ./containers short set > /dev/null 2>&1; then exit 1; else test $? = 132; fi
        if ./containers replace short source > /dev/null 2>&1; then exit 1; else test $? = 132; fi
        if ./containers splice stale source pointer > /dev/null 2>&1; then exit 1; else test $? = 132; fi
        if ./containers read after last shared owner > /dev/null 2>&1; then exit 1; else test $? = 132; fi
        if ./containers string view exceeds its backing array > /dev/null 2>&1; then exit 1; else test $? = 132; fi
        if ./containers stale element reference after vector storage moves > /dev/null 2>&1; then exit 1; else test $? = 132; fi
      done
      "$out/bin/ftlc" --pizlo-object -O2 -DTHREADED ${./containers.cpp} -o exceptions.o
      "$out/bin/ftlc-ptr-link" fugc exceptions.o exceptions
      FUGC_VERIFY=1 FUGC_SCRIBBLE=1 timeout 30 ./exceptions > result
      test "$(cat result)" = D

      for opt in -O0 -O3; do
        "$out/bin/ftlc" --pizlo-object "$opt" ${./threads.c} -o threads.o
        if "$out/bin/ftlc-ptr-link" small threads.o unsupported 2>error; then exit 1; fi
        grep -F 'small is single-threaded' error
        "$out/bin/ftlc-ptr-link" fugc threads.o threads
        FUGC_VERIFY=1 FUGC_SCRIBBLE=1 timeout 30 ./threads
        args=()
        for fault in worker-overrun freed-result expired-errno atomic-overrun revoked-read free-errno revoked-loop publish-stack; do
          args+=(x)
          status=0
          FUGC_VERIFY=1 FUGC_SCRIBBLE=1 timeout 10 ./threads "''${args[@]}" || status=$?
          test "$status" = 132 || { echo "$fault: expected SIGILL, got $status" >&2; exit 1; }
        done
      done

      "$out/bin/ftlc" --pizlo-object -O3 ${./parallel.c} -o parallel.o
      "$out/bin/ftlc-ptr-link" fugc parallel.o parallel
      FUGC_VERIFY=1 FUGC_SCRIBBLE=1 timeout 30 ./parallel 4 > checksum
      grep -Fx 3994369450 checksum

      # The first three modes and the last are correct programs. The others
      # race on a memory error. FUGC or a check must stop them unless the race
      # never happened.
      "$out/bin/ftlc" --pizlo-object -O3 ${./races.c} -o races.o
      "$out/bin/ftlc-ptr-link" fugc races.o races
      args=()
      for race in publish print teardown freed-node plain-pointer double-free double-realloc expired-local libc-loop; do
        for i in 1 2 3; do
          status=0
          FUGC_VERIFY=1 FUGC_SCRIBBLE=1 timeout 60 ./races "''${args[@]}" >races.out || status=$?
          case "$race:$status" in
            *:0|freed-node:13[23]|plain-pointer:132|double-*:13[23]|expired-local:132) ;;
            *) echo "$race: unexpected status $status" >&2; exit 1 ;;
          esac
          if [ "$race" = print ]; then test "$(grep -Ecx 'worker [0-3] line [0-9]+' races.out)" = 8000; fi
        done
        args+=(x)
      done

      # Libc calls wait without stopping FUGC or another worker. Mode 1 must
      # finish. In mode 3, a check may instead find the path without a terminator.
      for opt in -O0 -O3; do
        "$out/bin/ftlc" --pizlo-object "$opt" ${./waits.c} -o waits.o
        "$out/bin/ftlc-ptr-link" fugc waits.o waits
        for env in FUGC_VERIFY=1 FTLC_SERIAL=1; do
          args=()
          for wait in finish:0 freed-buffer:132 racing-path:0 bad-handle:132 closed-stream:0; do
            status=0
            env "$env" FUGC_SCRIBBLE=1 PZ_WAITS=yes timeout 60 ./waits "''${args[@]}" </dev/null || status=$?
            case "$wait:$status" in
              *:0:0|*:132:132|racing-path:0:132) ;;
              *) echo "$wait $opt $env: unexpected status $status" >&2; exit 1 ;;
            esac
            args+=(x)
          done
        done
      done

      "$out/bin/ftlc" --pizlo-object -O3 ${./reread.c} -o reread.o
      "$out/bin/ftlc-ptr-link" fugc reread.o reread
      timeout 60 ./reread

      # Without store barriers in main, FUGC's verifier finds unmarked objects.
      "$out/bin/ftlc" --pizlo-object -O3 ${./barrier.c} -o barrier.o
      "$out/bin/ftlc-ptr-link" fugc barrier.o barrier
      FUGC_VERIFY=1 FUGC_SCRIBBLE=1 timeout 30 ./barrier

      # Verify one --pizlo-object ELF links and runs identically on small and FUGC.
      FUGC_VERIFY=1 FUGC_SCRIBBLE=1 timeout 30 ${final.passthru.boxes}/bin/boxes
      "$out/bin/ftlc" --pizlo-object -O3 ${./fugc.c} -o fugc.o
      "$out/bin/ftlc-ptr-link" small fugc.o fugc-small
      "$out/bin/ftlc-ptr-link" fugc fugc.o fugc-real
      ./fugc-small
      FUGC_VERIFY=1 FUGC_SCRIBBLE=1 ./fugc-real
      for n in $(seq 2 25); do
        args=$(seq 2 "$n")
        for bin in ./fugc-small ./fugc-real; do
          status=0
          if [ "$bin" = ./fugc-real ]; then
            FUGC_VERIFY=1 FUGC_SCRIBBLE=1 "$bin" $args >/dev/null 2>&1 || status=$?
          else
            "$bin" $args >/dev/null 2>&1 || status=$?
          fi
          test "$status" = 132 || { echo "Expected SIGILL (132) for $bin argc=$n, got $status" >&2; exit 1; }
        done
      done

      for pair in "jumps:${./jumps.c}" "pointers:${./pointers.c}" "callbacks:${./callbacks.c}" \
                  "objects:${./objects.c}" "stack:${./stack.c}" "libc:${./libc.c}" \
                  "posix:${./posix.c}" "directories:${./directories.c}" "calendar:${./calendar.c}" \
                  "varargs:${./varargs.c}" "stdfil:${./stdfil.c}"; do
        name=''${pair%%:*}
        src=''${pair#*:}
        "$out/bin/ftlc" --pizlo-object -O3 "$src" -o "$name.o"
        "$out/bin/ftlc-ptr-link" small "$name.o" "$name-small"
        "$out/bin/ftlc-ptr-link" fugc "$name.o" "$name-fugc"
        for kind in small fugc; do
          run="$work/run-$name-$kind"
          mkdir -p "$run"
          bin="$work/$name-$kind"
          if [ "$kind" = fugc ]; then export FUGC_VERIFY=1 FUGC_SCRIBBLE=1; else unset FUGC_VERIFY FUGC_SCRIBBLE; fi
          case "$name" in
            libc|varargs) (cd "$run" && printf x | "$bin" >/dev/null) ;;
            posix)        (cd "$run" && PZ_TEST=Abc "$bin" >/dev/null) ;;
            jumps|stdfil)
              (cd "$run" && "$bin" >/dev/null)
              faults=34
              if [ "$name" = stdfil ]; then faults=6; fi
              for n in $(seq 1 "$faults"); do
                args=()
                for _ in $(seq 1 "$n"); do args+=(x); done
                status=0
                (cd "$run" && "$bin" "''${args[@]}" >/dev/null) || status=$?
                test "$status" = 132 || { echo "Expected SIGILL (132) for $bin fault=$n, got $status" >&2; exit 1; }
              done
              ;;
            *)            (cd "$run" && "$bin" >/dev/null) ;;
          esac
        done
      done
      unset FUGC_VERIFY FUGC_SCRIBBLE
      runHook postInstallCheck
    '';
    meta = ftlc.meta // {
      description = "Experimental FTLC with pointer-typed IR and opt-in capability checks";
    };
  }
)
