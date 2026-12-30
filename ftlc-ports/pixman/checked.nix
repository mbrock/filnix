{
  ports,
  final,
  prev,
  ...
}:
with ports;
let
  small = prev.lib.hasInfix "fil-ftlc-small" final.stdenv.cc.name;
in
[
  # The Fil-C port replaces Nixpkgs' static library flags. FUGC uses
  # pthread keys for the fast path cache and small has just one thread.
  (addMesonFlag "-Ddefault_library=static")
  (addMesonFlag "-Dtls=disabled")
  # Only the test utilities use libpng. Its longjmp cannot link with workers.
  (
    if small then addCFlag "-DPIXMAN_NO_TLS" else addMesonFlag "-Dlibpng=disabled"
  )
  (use (old: {
    # Exercise scanline alignment and the per-thread fast path cache.
    doCheck = true;
    mesonCheckFlags = [
      "fetch-test"
      "gradient-crash-test"
      "region-test"
    ]
    ++ prev.lib.optional (!small) "thread-test";

    # FTLC already defines __inline__ as inline. Avoid a macro cycle.
    postPatch =
      (old.postPatch or "")
      + ''
        substituteInPlace pixman/pixman-compiler.h \
          --replace-fail '#   define inline __inline__' ""
        # Align scanlines by offset so the pointer retains its bounds.
        substituteInPlace pixman/pixman-general.c \
          --replace-fail '((uint8_t *)((((uintptr_t)(addr)) + 15) & (~15)))' \
                         '((addr) + (-(uintptr_t)(addr) & 15))'
        # Round back to float before the rest of the blend calculation.
        substituteInPlace pixman/pixman-combine-float.c \
          --replace-fail 'sqrtf (d * da)' '(float) sqrt (d * da)'
      ''
      + prev.lib.optionalString small ''
        # Meson links all tests, but small cannot create worker threads.
        substituteInPlace test/meson.build \
          --replace-fail "tests += 'thread-test'" "tests += []"
      '';
  }))
]
