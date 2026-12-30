{ ports, prev, ... }:
with ports;
[
  # Keep the security patches and use upstream's buffered reads. The three
  # Linux-only patches switch to file mappings and change their index type.
  (use (old: {
    patches = builtins.filter (p: !prev.lib.hasInfix "bug-632585" (toString p)) old.patches;
  }))
]
