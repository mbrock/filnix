{ ports, final, ... }:
with ports;
[
  (configure "--without-modules")
  (configure "ax_cv_have_func_attribute_destructor=no")
  (use (old: {
    buildInputs = old.buildInputs ++ [ final.libiconv ];
  }))
]
++ final.lib.optional (final.lib.hasInfix "fil-ftlc-small" final.stdenv.cc.name) (
  configure "--without-threads"
)
