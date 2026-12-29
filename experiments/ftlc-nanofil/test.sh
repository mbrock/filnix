set -euo pipefail
ulimit -c 0
cc=$1
shift
"$cc" -c "$1" -o functions.o
clang -O2 "$2" functions.o -o mixed
FUGC_SCRIBBLE=1 FUGC_VERIFY=1 ./mixed

trap_check() {
  if "./$1" "$2" >trap.log 2>&1; then
    echo "expected a Fil-C trap: $1 $2" >&2
    exit 1
  fi
  grep -F "filc safety error: $3" trap.log
  if [[ $1 == jump ]]; then
    grep -F ": $4" trap.log
  elif [[ $1 == callbacks || $2 == exhausted ]]; then
    # Runtime helpers report the caller in the first frame of the trace.
    sed -n '2p' trap.log | grep -F ": $4"
  else
    grep -A1 '^semantic origin:' trap.log | grep -F ": $4"
  fi
}
trap_check mixed read 'cannot read pointer with ptr >= upper' sum
trap_check mixed past 'cannot read pointer with ptr >= upper' main
trap_check mixed write 'cannot write pointer with ptr >= upper' relay
trap_check mixed freed 'cannot read pointer to free object' sum

"$cc" "$3" -o demo
output=$(./demo)
test "$output" = 'Read the last element.'
trap_check demo bad 'cannot read pointer with ptr >= upper' main
if [[ $cc == ftlc-nanofil ]]; then
  "$cc" --checked-ir "$1" -o checked.ir
  grep -q raw_store_pointer checked.ir
  echo 'int g; int get(void) { return g; }' > unsupported.c
  error='unsupported GlobalAddr'
else
  "$cc" -c "$4" -o globals.o
  clang -O2 "$5" globals.o -o globals
  output=$(FUGC_SCRIBBLE=1 FUGC_VERIFY=1 ./globals)
  test "$output" = $'bias: 113\nsecond: 111'
  trap_check globals read 'cannot read pointer with ptr >= upper' probe
  trap_check globals string 'cannot write to read-only object' probe
  trap_check globals zero 'cannot write to read-only object' probe

  "$cc" -c "$6" -o callbacks.o
  clang -O2 "$7" callbacks.o -o callbacks
  output=$(FUGC_SCRIBBLE=1 FUGC_VERIFY=1 ./callbacks)
  test "$output" = 'result: 3.50'
  trap_check callbacks null 'cannot access pointer with null object' apply
  trap_check callbacks data 'cannot access pointer as function, object' apply
  trap_check callbacks offset 'cannot access pointer as function with ptr != aux' apply

  "$cc" -c "$8" -o varargs.o
  clang -O2 "$9" varargs.o -o varargs
  FUGC_SCRIBBLE=1 FUGC_VERIFY=1 ./varargs
  trap_check varargs exhausted 'cannot read pointer with ptr >= upper' bad_list
  trap_check varargs pointer 'cannot read pointer with null object' bad_list

  # A count, an alignment gap and 15 x87 values fill the inline buffer.
  # One more value would overwrite the first two pointer shadows.
  cat > overflow.c <<'EOF'
extern void consume(int, ...);
void overflow(long double x) {
    consume(16, x,x,x,x, x,x,x,x, x,x,x,x, x,x,x,x);
}
EOF
  if "$cc" -c overflow.c -o overflow.o 2>error.log; then exit 1; fi
  grep -F 'argument packet exceeds 256 bytes' error.log
  test ! -e overflow.o

  cat > math-smoke.c <<'EOF'
#include <math.h>
#include <stdio.h>
static float add(float x, float y) { return x + y; }
int main(int argc, char **argv) {
    float x = argc * 0.75f;
    double y = x / 2.0;
    printf("%a %a %a %a %d\n", sin(y), cosf(x), pow(y, x), add(0x1p24f, argc), (int)(-x * 10));
    return 0;
}
EOF
  clang -O1 math-smoke.c -lm -o math-ref
  ./math-ref >expected
  "$cc" math-smoke.c -o math-smoke
  ./math-smoke >actual
  diff -u expected actual

  cat > jump.c <<'EOF'
#include <signal.h>
#include <setjmp.h>
static jmp_buf outer, inner;
static volatile int seen;
static void handler(int n) { seen = n; }
static void expired(void) { if (setjmp(outer)) seen = 0; }
static void resume(void) { longjmp(inner, 513); }
int main(int argc, char **argv) {
    signal(SIGUSR1, handler);
    raise(SIGUSR1);
    if (seen != SIGUSR1) return 1;
    if (argc > 1) { expired(); longjmp(outer, 3); }
    int x = 42, *p = &x;
    switch (setjmp(outer)) {
    case 0:
        switch (setjmp(inner)) {
        case 0: resume(); return 2;
        case 513: longjmp(outer, 0); return 3;
        default: return 4;
        }
    case 1: return *p != 42;
    default: return 5;
    }
}
EOF
  "$cc" jump.c -o jump
  FUGC_SCRIBBLE=1 FUGC_VERIFY=1 ./jump
  trap_check jump expired 'cannot longjmp unless the setjmp destination is on the stack' main

  cat > vector.c <<'EOF'
#include <immintrin.h>
int main(int argc, char **argv) {
    char data[32];
    __m256i *p = (__m256i *)(data + 1);
    if (argv[1][0] == 'w') _mm256_storeu_si256(p, _mm256_setzero_si256());
    else (void)_mm256_loadu_si256(p);
    return 0;
}
EOF
  "$cc" vector.c -o vector
  trap_check vector read 'cannot read 32 bytes when upper - ptr = 31' main
  trap_check vector write 'cannot write 32 bytes when upper - ptr = 31' main

  # Several programs include argv[0] in their results. Use the same name
  # and input for each compiler. Supply missing declarations to Clang.
  export TZ=UTC
  for src in src/tools/train/*.c; do
    name=${src##*/}
    name=${name%.c}
    echo "Checking $src"
    flags=()
    case $name in
      ints|printf) flags=(-include stddef.h) ;;
      text) flags=(-include stdlib.h) ;;
      simd) flags=(-mavx2 -mpopcnt) ;;
    esac
    if [[ $name == simd ]] && ! grep -qw avx2 /proc/cpuinfo; then
      # FTLC only needs SSE2. The byte sum is './simd' plus 4090 ones.
      echo '1204 84 1' >expected
      : >expected.err
    else
      clang -O1 "${flags[@]}" "$src" -lm -o "$name"
      "./$name" <<<$'42\n-17\n-25\n9' >expected 2>expected.err
      if [[ $name == app ]]; then ./app sort -42 >>expected 2>>expected.err; fi
    fi
    "$cc" "$src" -o "$name"
    FUGC_SCRIBBLE=1 FUGC_VERIFY=1 "./$name" <<<$'42\n-17\n-25\n9' >actual 2>actual.err
    if [[ $name == printf ]]; then
      # Only the address printed by %p varies between runs.
      sed -Ei '1s/ 0x[0-9a-f]+ %$/ ADDRESS %/' expected actual
    elif [[ $name == app ]]; then
      ./app sort -42 >>actual 2>>actual.err
      sed -Ei 's/[0-9]{4}-[0-9]{2}-[0-9]{2} [0-9]{2}:[0-9]{2}:[0-9]{2} UTC/TIME UTC/' expected actual
    fi
    diff -u expected actual
    diff -u expected.err actual.err
  done
  # With more arguments stdlib.c exits with the remainder returned by div.
  status=0
  ./stdlib a b c d e >actual || status=$?
  test "$status" = 2
  echo '_Thread_local int g; int get(void) { return g; }' > unsupported.c
  error='unsupported global'
fi

# A scalar-only module must still export a Fil-C entry point.
echo 'int main(void) { return 0; }' > scalar.c
"$cc" scalar.c -o scalar
./scalar

if "$cc" -c unsupported.c -o unsupported.o 2>error.log; then exit 1; fi
grep -F "$error" error.log
test ! -e unsupported.o
