# How to patch an FTLC package

`pkgsFtlc` applies these ports only to target packages. It shares the
[port DSL](../ports/default.nix) with Fil-C, but each compiler has its own
patches. Native build tools still use the build machine's packages.

Create a directory named after the top-level Nixpkgs attribute, even when
the source package has a different name. Put the patch and a `default.nix`
that returns a list of steps in that directory. For example:

```nix
{ ports, ... }:
with ports;
[
  (patch ./static.patch)
  (configure "--disable-shared")
]
```

Use `arg` to override package arguments and `use` to change derivation
attributes. A port can also take `final` for target dependencies and
`prev` for packages before this overlay. See [GNU Hello](hello/default.nix)
for a working example.

The overlay discovers directories automatically. Stage the new files so
the flake sees them, then build and run the result from the repository root:

```sh
git add ftlc-ports/hello
nix build .#pkgsFtlc.hello -L
./result/bin/hello
```
