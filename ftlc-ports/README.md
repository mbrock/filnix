# How to patch an FTLC package

`pkgsFtlcChecked` and `pkgsFtlcCheckedSmall` use the [Fil-C package
constructor](../flake/pkgs.nix) with a [static FTLC compiler](../flake/fil-ftlc.nix).
They inherit the Fil-C ports and build tools, then apply `common.nix` and
`checked.nix` in that order. Plain `pkgsFtlc` applies only `common.nix` to
Nixpkgs. Both files are optional.

Keep fixes that work with either compiler in the shared port. For example,
the [OpenSSL port](../ports/openssl.nix) selects portable C for static builds.
The [checked recipe](openssl/checked.nix) adapts callbacks and threads.
CPython is a version exception: the checked GC and static module patches
target 3.14, while Fil-C uses 3.12.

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

FTLC compiles archive members when a program links them. For a library,
link and run a small consumer before counting a successful build.

The overlay discovers directories automatically. Stage the new files so
the flake sees them, then build and run the result from the repository root:

```sh
git add ftlc-ports/hello
for set in pkgsFtlc pkgsFtlcChecked pkgsFtlcCheckedSmall; do
  nix build -L ".#$set.hello" && ./result/bin/hello
done
```
