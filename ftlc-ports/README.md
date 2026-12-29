# How to patch an FTLC package

`pkgsFtlc` applies `common.nix` to target packages. `pkgsFtlcChecked` and
`pkgsFtlcCheckedSmall` start with the [Fil-C overlay](../flake/fil-ftlc.nix)
and its exceptions, then apply `common.nix` followed by `checked.nix`.
Both files are optional. Native tools still use the build machine's packages.

Create a directory named after the top-level Nixpkgs attribute, even when
the source package has a different name. Put the patch beside the recipe
that uses it. Each recipe returns a list of [port steps](../ports/default.nix):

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
`prev` for packages before this overlay. For example, GNU Hello's
[checked recipe](hello/checked.nix) sees the result of its
[shared recipe](hello/common.nix) through `prev`.

The overlay discovers directories automatically. Stage the new files so
the flake sees them, then build and run the result from the repository root:

```sh
git add ftlc-ports/hello
for set in pkgsFtlc pkgsFtlcChecked pkgsFtlcCheckedSmall; do
  nix build -L ".#$set.hello" && ./result/bin/hello
done
```
