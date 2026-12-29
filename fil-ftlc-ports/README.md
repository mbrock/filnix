# How to patch a checked-FTLC package

`pkgsFilFtlc` layers these ports on top of [`ftlc-ports`](../ftlc-ports/README.md) for target packages built with checked FTLC (`experiments/ftlc-ptr`). Plain FTLC fixes live in `ftlc-ports`; keep only checked-FTLC-specific patches and flags here. Native build tools still use the build machine's packages.

Create a directory named after the top-level Nixpkgs attribute, even when the source package has a different name. Put the patch and a `default.nix` that returns a list of steps in that directory. For example:

```nix
{ ports, ... }:
with ports;
[
  (patch ./checked.patch)
  (configure "ac_cv_func_example=no")
]
```

Use `arg` to override package arguments and `use` to change derivation attributes. A port can also take `final` for target dependencies and `prev` for packages after `ftlc-ports` has run.

The overlay discovers directories automatically. Stage the new files so the flake sees them, then build and run the result from the repository root:

```sh
git add fil-ftlc-ports/hello
nix build .#pkgsFilFtlc.hello -L
./result/bin/hello
```

`pkgsFilFtlc` links executables with FUGC by default. Use `pkgsFilFtlcSmall` or `lib.x86_64-linux.mkPkgsFilFtlc { collector = "small"; }` to link single-threaded programs with the small collector instead.
