{ ports, final, ... }:
final.lib.optional (final.lib.hasInfix "fil-ftlc-small" final.stdenv.cc.name) (
  ports.configure "--disable-xml-thread-safe"
)
