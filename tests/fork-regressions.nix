# Compiler and runtime fixes in the mbrock/fil-c fork, each found by a port:
# __sync pointer atomics (cffi), unions inside by-value records (fmt),
# function descriptors that bind locally, so RTLD_LOCAL isolates same-named
# functions (SDL_compat), and unwinds that survive a cleanup throwing and
# catching its own exception, or a switch to a fiber that does (Nix); and
# PHP 8.5 allocator work: small payload memmove/memset through libc, and
# FUGC keeping freshly swept pages from the scavenger until they are reused,
# and a glibc memcmp that does not heap-allocate on every call.
{
  pkgsFilc,
  suite ? "all",
}:
let
  cases = {
    sync-pointer-atomics = ''
      $CC $opt ${./fork-regressions/sync-pointer-atomics.c} -o sync
      ./sync | grep -qx '42 7 7 42 (nil)'
    '';
    union-record-abi = ''
      $CXX -std=c++17 $opt ${./fork-regressions/union-record-abi.cpp} -o union
      ./union | grep -qx '42 42 42'
    '';
    cas-expected-cap = ''
      $CXX -std=c++17 $opt ${./fork-regressions/cas-expected-cap.cpp} -pthread -o cas
      for iteration in $(seq 1 5); do
        timeout 120 ./cas
      done
    '';
    descriptors = ''
      D=${./fork-regressions/descriptors}
      $CC $opt -shared -fPIC $D/a.c -o liba.so
      # Clang may fold same-TU calls at -O2 unless interposition is explicit.
      $CC $opt -fsemantic-interposition -shared -fPIC $D/b.c -o libb.so
      $CC $opt $D/main.c -L. -la -Wl,-rpath,$PWD -o main
      ./main $PWD/libb.so | tee desc.log
      grep -qx 'which()=1 dlsym(which)()=2 callwhich()=1 whichptr()()=1' desc.log
      $CC $opt -fsemantic-interposition -shared -fPIC -Wl,-Bsymbolic $D/b.c -o libb.so
      ./main $PWD/libb.so | tee desc-symbolic.log
      grep -qx 'which()=1 dlsym(which)()=2 callwhich()=2 whichptr()()=2' desc-symbolic.log
    '';
    nested-cleanup = ''
      E=${./fork-regressions/exception-unwind}
      $CXX $opt $E/nested-cleanup.cpp -o nested
      ./nested > nested.log
      printf 'outer caught outer after 6 inner catches\nagain outer\n' > nested.expected
      cmp nested.expected nested.log
    '';
    payload-memops = ''
      $CC $opt ${./fork-regressions/payload-memops.c} -pthread -o memops
      timeout 300 ./memops | grep -qx 'payload memops ok'
    '';
    memcmp-noalloc = ''
      $CC $opt ${./fork-regressions/memcmp-noalloc.c} -o memcmp
      timeout 300 ./memcmp | tee memcmp.log
      grep -qx 'memcmp noalloc ok' memcmp.log
    '';
    derived-arg-roots = ''
      $CC $opt ${./fork-regressions/derived-arg-roots.c} -o roots
      timeout 300 ./roots | grep -qx ok
    '';
    scavenge-hold = ''
      $CC $opt ${./fork-regressions/scavenge-hold.c} -o hold
      FUGC_SCAVENGE_HOLD_MS=3000 timeout 120 ./hold | tee hold.log
      grep -qx 'scavenge hold ok' hold.log
    '';
    # Kernel UAPI records such as v4l2_ext_control put a pointer union at a
    # misaligned offset. Those words are capability-free bytes: integers
    # round-trip, aligned union pointers keep their capability, and a
    # misaligned store, a by-value copy of the union, or a pointer copied
    # through the bytes traps.
    union-misaligned = ''
      U=${./fork-regressions/union-misaligned}
      $CC $opt -I$U $U/storage.c $U/utils.c -o storage
      ./storage
      for t in storefail:'alignment requirement of 8 bytes not met' \
               byvalfail:'alignment requirement of 8 bytes not met' \
               copyfail:'cannot read pointer with null object'; do
        $CC $opt -I$U $U/''${t%%:*}.c $U/utils.c -o fail
        if ./fail > fail.log 2>&1; then
          echo "''${t%%:*} did not trap"; exit 1
        fi
        grep -q 'filc safety error' fail.log
        grep -q "''${t#*:}" fail.log
      done
    '';
    fiber-unwind = ''
      E=${./fork-regressions/exception-unwind}
      $CXX $opt $E/fiber.cpp -o fiber
      ./fiber > fiber.log
      printf 'coroutine unwound\nmain caught: from coroutine\n' > fiber.expected
      cmp fiber.expected fiber.log
    '';
  };
  # Release 0.687 lacks these staging changes. Keep their assertions strict
  # in an opt-in comparison diagnostic, not in the release passing contract.
  knownReleaseGaps = [
    "cas-expected-cap" # Failed CAS can lose the winning pointer's capability.
    "descriptors" # dlsym can call the wrong module's implementation.
    "memcmp-noalloc" # Release memcmp still allocates per call.
    "scavenge-hold" # Release has no swept-page reuse hold.
    "union-misaligned" # Release predates the union storage series.
  ];
  selectedCases =
    if suite == "all" then
      cases
    else if suite == "release" then
      builtins.removeAttrs cases knownReleaseGaps
    else if suite == "release-known-gaps" then
      pkgsFilc.lib.getAttrs knownReleaseGaps cases
    else
      throw "Unknown fork-regressions suite: ${suite}";
  tests = pkgsFilc.lib.mapAttrs (
    name: body:
    pkgsFilc.stdenv.mkDerivation {
      name = "filc-fork-${name}-check";
      dontUnpack = true;
      buildPhase = ''
        export FUGC_THREADS=2
        for opt in -O0 -O2; do
          ${body}
        done
      '';
      installPhase = "touch $out";
    }
  ) selectedCases;
in
pkgsFilc.runCommand
  "filc-fork-regressions${
    pkgsFilc.lib.optionalString (suite != "all") "-${suite}"
  }-check"
  { passthru = { inherit tests; }; }
  ''
    test -e ${pkgsFilc.lib.concatStringsSep " -a -e " (map toString (builtins.attrValues tests))}
    touch $out
  ''
