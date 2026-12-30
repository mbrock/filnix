{ ports, ... }:
with ports;
[
  # Use the portable implementation rather than runtime CPU dispatch.
  (configure "--disable-fat")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Without -I the driver treats the directory as a second input.
      sed -i 's|^ *\([$]{top_builddir}/src/\)$| -I\1|' src/Makefile.am
      substituteInPlace configure.ac --replace-fail 'test "$ax_cv_have_ssse3_ext" = "yes"' false
    '';
  }))
]
