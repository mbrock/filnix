# filnix — Fil-C as a Nix toolchain

[Fil-C](https://github.com/pizlonator/fil-c) is Filip Pizlo's memory-safe implementation of C and C++. Every
pointer carries an invisible capability, every access is bounds-checked, and a
concurrent garbage collector turns use-after-free into a clean trap. Ordinary
C code compiles unchanged, or nearly so, and there is no `unsafe` escape hatch.

This flake builds the Fil-C toolchain with Nix and plugs it into nixpkgs as a
cross-compilation target. You get `pkgsFilc`: a package set in which
everything, including libc, is compiled with Fil-C.

We also develop [nanofil](nanofil/), a C compiler written in Gallina,
Rocq's programming language. It emits x86-64 code for the Fil-C runtime.
You can [compile a loop in your browser](https://filnix.org/nanofil/play/#sum)
or [build the native compiler](nanofil/docs/gallina-backend.md).

The ordinary `filcc` compiler and `pkgsFilc` package set use upstream's
[0.688 version commit](https://github.com/pizlonator/fil-c/commit/519ddc9e3a3831ad5ffdda77c0181dcce934e4f8).
Compiler/runtime experiments are opt-in through
`filcc-staging` and `pkgsFilcStaging`, on the same Filnix `main` branch.

The flake exports `x86_64-linux` and `aarch64-linux` outputs. ARM64 remains
experimental; see [the toolchain notes](docs/upstream-updates.md) for validation limits.

## Quick start

You do not need to know Nix to use Filnix. This section shows how to install
Nix, turn on the Filnix binary cache, and open a shell in which your own C or
C++ project builds with Fil-C against Fil-C builds of its libraries.

### Install Nix and the binary cache

The Determinate Nix installer works on Fedora with SELinux, on Ubuntu, Debian
and most other x86-64 Linux distributions, and it enables flakes:

``` bash
curl -fsSL https://install.determinate.systems/nix | sh -s -- install
```

Then tell Nix about the Filnix binary cache, so that it downloads the Fil-C
compiler and libraries instead of compiling LLVM and glibc on your machine:

``` bash
sudo tee -a /etc/nix/nix.custom.conf <<'EOF'
extra-substituters = https://filc.cachix.org
extra-trusted-public-keys = filc.cachix.org-1:8rA7kXyu1HaJuMTsAKfA9fU/+r8YtLv5KiZ5hfDNZMk=
EOF
sudo systemctl restart nix-daemon
```

If you installed Nix another way, put the same two lines in
`/etc/nix/nix.conf`, or run `cachix use filc`.

### A shell for your own C or C++ project

Save this as `flake.nix` in your project's directory. It describes the shell:
the build tools in `nativeBuildInputs` are ordinary programs for your machine,
and the libraries in `buildInputs` are compiled with Fil-C.

``` nix
{
  inputs.filnix.url = "github:mbrock/filnix";

  outputs =
    { filnix, ... }:
    let
      fil = filnix.legacyPackages.x86_64-linux.pkgsFilc;
    in
    {
      devShells.x86_64-linux.default = fil.mkShell {
        nativeBuildInputs = with fil.buildPackages; [
          cmake
          ninja
          pkg-config
          python3
          wayland-scanner
        ];
        buildInputs = with fil; [
          dbus
          libxkbcommon
          wayland
          wayland-protocols
          # pkg-config also asks for these, via dbus-1.pc and wayland-client.pc.
          systemdLibs
          libffi
        ];
      };
    };
}
```

If the project is a Git repository, run `git add flake.nix` first, because
Nix only sees files that Git tracks. Then enter the shell and build as usual:

``` bash
nix develop
cmake -B build -G Ninja
cmake --build build
```

Inside the shell, `cc`, `c++`, `$CC` and `$CXX` are the Fil-C compiler, and
`pkg-config` and CMake's `pkg_check_modules` find the Fil-C libraries. No
CMake toolchain file is needed. If `pkg-config` reports a library outside
`/nix/store`, that library is missing from `buildInputs`. The first
`nix develop` downloads about 700 MB and writes `flake.lock`, which pins the
Filnix version until you run `nix flake update`.

The program you build runs directly on your desktop. It loads the Fil-C
loader and libraries from `/nix/store`, and it talks to your normal Wayland
compositor and D-Bus session bus through `WAYLAND_DISPLAY`,
`XDG_RUNTIME_DIR` and `DBUS_SESSION_BUS_ADDRESS`, which your desktop session
already sets. Re-enter `nix develop` after running `nix-collect-garbage`,
which can delete libraries that no shell is using.

To use more libraries, search for a nixpkgs attribute name on
<https://search.nixos.org/packages> and add it to `buildInputs`.

### Other things to try

Compile a program directly:

``` bash
nix run github:mbrock/filnix#filcc -- hello.c -o hello
nix run github:mbrock/filnix#filc++ -- hello.cc -o hello
```

Build a package from nixpkgs with Fil-C:

``` bash
nix build github:mbrock/filnix#pkgsFilc.sqlite
nix build github:mbrock/filnix#pkgsFilc.python3
```

Or open a shell with a curated set of memory-safe tools:

``` bash
nix run github:mbrock/filnix#baseline
```

### Installing the compiler

`filcc` is a self-contained toolchain: a wrapped Clang with the Fil-C runtime,
libc and libc++, plus binutils. Install it into your profile:

``` bash
nix profile add github:mbrock/filnix#filcc
cc hello.c -o hello
c++ hello.cc -o hello
```

It provides `cc`, `c++`, `clang`, `clang++`, `ld` and the other binutils, so
it will shadow any compiler already on your `PATH`. Binaries it produces load
Fil-C's own dynamic linker and libc from the Nix store, so they run on any
x86_64 Linux machine that has those store paths.

### Experimental staging toolchain

Use staging explicitly for compiler experiments and package-build campaigns:

``` bash
nix run github:mbrock/filnix#filcc-staging -- hello.c -o hello
nix run github:mbrock/filnix#filc++-staging -- hello.cc -o hello
nix build github:mbrock/filnix#pkgsFilcStaging.sqlite
```

In a consuming flake, select `filnix.legacyPackages.x86_64-linux.pkgsFilcStaging`
instead of `pkgsFilc`. Campaigns using `lib.${system}.mkPkgsFilc` can pass
`staging = true;` alongside their existing options. Compiler, runtime, libc,
libc++ and assembler all come from that variant; do not mix libraries from
the two package sets. Ordinary packages, demos and NixOS modules stay on the
release toolchain, with no automatic fallback to staging.

Staging preserves our fork's union/varargs experiments and residual runtime
fixes, including the local cancellation patches. It is not a supported release
or a memory-safety guarantee. The current snapshot even predates 0.686's tighter
`zunsafe_*` opt-in. See [the release/fork comparison and update workflow](docs/upstream-updates.md).

### Using it in your own project

Build your project with `pkgsFilc` and its libraries come from `pkgsFilc`
too, so the whole program is memory safe:

``` nix
{
  inputs.filnix.url = "github:mbrock/filnix";

  outputs = { filnix, ... }:
    let
      pkgsFilc = filnix.legacyPackages.x86_64-linux.pkgsFilc;
    in {
      packages.x86_64-linux.default = pkgsFilc.stdenv.mkDerivation {
        pname = "hello";
        version = "0.1";
        src = ./.;
        nativeBuildInputs = [ pkgsFilc.buildPackages.pkg-config ];
        buildInputs = [ pkgsFilc.zlib ];
        buildPhase = ''
          $CC -O2 hello.c -o hello $($PKG_CONFIG --cflags --libs zlib)
        '';
        installPhase = "install -Dm755 hello $out/bin/hello";
      };

      devShells.x86_64-linux.default = pkgsFilc.mkShell {
        nativeBuildInputs = [ pkgsFilc.buildPackages.pkg-config ];
        buildInputs = [ pkgsFilc.zlib ];
      };
    };
}
```

The [package guide](docs/porting.md) includes a complete example. Use
`$PKG_CONFIG` to invoke the wrapper for the Fil-C target.

Projects that use CMake, Meson or Autotools work the same way. Add the tool to
`nativeBuildInputs` and let the usual `stdenv` phases run. Tools in
`nativeBuildInputs` come from `pkgsFilc.buildPackages` and run natively.
Everything in `buildInputs` is compiled with Fil-C.

### NixOS and finix

filnix's NixOS is a whole system whose `pkgs` is the Fil-C package set:
systemd, PAM, D-Bus, OpenSSH and every service you enable are Fil-C builds.
Only the kernel, the bootloader and a short list of exceptions
([lib/native-exceptions.nix](lib/native-exceptions.nix)) stay native, and
you add your own as Nix values:

``` nix
nixosConfigurations.host = filnix.lib.nixosSystem {
  modules = [
    { filc.native = native: { inherit (native) tailscale; }; }
    ./configuration.nix
  ];
};
```

To try it, boot the base image (it logs `demo` in on the console; SSH takes
keys only), or take its qcow2 from a release:

``` bash
nix run github:mbrock/filnix#nixos-vm
```

The same module is `nixosModules.default` and, for
[finix](docs/finix.md), `finixModules.default`. `filc-ps` on the machine
checks that every running process is Fil-C or an allowed exception; the VM
tests run it after Nixpkgs' own tests of each service. On x86-64, Fil-Rust
builds fish and the NixOS boot and activation tools. [The NixOS notes](docs/nixos.md)
cover unported Rust and Go packages, NSS and memory use. `pkgsFilc.nix` is Nix itself built
with Fil-C; it passes Nix's unit and functional tests.

### PHP

`pkgsFilc.php` is PHP 8.5 with its bundled and common PECL extensions.
`nix build .#php-dist` makes a relocatable tarball that runs on any x86-64
Linux without Nix, and `.#php-docker` an OCI image of it. See
[docs/php.md](docs/php.md).

### /opt/fil without Nix

`nix build .#optfil` makes a tarball of `/opt/fil` in the layout of upstream's
binary distribution: `filcc` and `fil++` with the Fil-C runtime, glibc, libc++
and headers, and some forty memory-safe programs and libraries. It compiles
and runs programs on any x86-64 Linux without Nix. See
[docs/optfil.md](docs/optfil.md).

`nix build .#filroot` makes the same tree relocatable: it works wherever it
is unpacked, also read-only, and programs built with it run through its
launchers. See [docs/filroot.md](docs/filroot.md).

## How it works

### The toolchain

`toolchain.nix` turns upstream's shell-script build into a chain of
derivations:

| Stage | File | What it is |
|----|----|----|
| `filc0` | `compiler/filc0.nix` | Clang 20 with the FilPizlonator pass |
| `yolo-glibc` | `runtime/yolo-glibc.nix` | Unsafe glibc underneath the runtime |
| `compiler-rt` | `runtime/compiler-rt.nix` | CRT files and builtins |
| `libpizlo` | `runtime/libpizlo.nix` | Runtime: libpas, FUGC collector, syscall wrappers |
| `filc-glibc` | `runtime/filc-glibc.nix` | glibc compiled with Fil-C |
| `libcxx` | `compiler/libcxx.nix` | libc++ and libc++abi compiled with Fil-C |
| sysroot, binutils | `toolchain/` | Headers, libraries and the Fil-C dynamic loader |
| `filcc` | `toolchain/wrappers.nix` | A standard nixpkgs `cc-wrapper` around all of it |

`filcc` is an ordinary nixpkgs C compiler that happens to emit memory-safe
code, so `pkgs.overrideCC stdenv filcc` works as you would expect.

Each toolchain uses one Fil-C monorepo revision. `lib/filc-upstream.json` pins
the exact official release commit; `lib/filc-staging.json` independently pins
our [fork](https://github.com/mbrock/fil-c). The same derivations build both. The official toolchain retains Nix
path, wrapper and locale integration, but not our unmerged compiler/runtime
semantic changes. Only the relevant subtrees are hashed, so changes elsewhere
in upstream do not rebuild the compiler. To work on the compiler without
rebuilding it from scratch, see [docs/llvm-dev.md](docs/llvm-dev.md).

### pkgsFilc

The flake imports nixpkgs as a cross build for
`x86_64-unknown-linux-gnufilc0`, with `filcc` as the cross `stdenv`:

``` nix
pkgsFilc = import nixpkgs {
  localSystem = "x86_64-linux";
  crossSystem.config = "x86_64-unknown-linux-gnufilc0";
  config.replaceCrossStdenv = { baseStdenv, ... }:
    baseStdenv.override { cc = filcc; };
  crossOverlays = [ (import ./ports/overlay.nix pkgs) ];
};
```

The `gnufilc0` ABI tag is recognized by a lightly patched nixpkgs,
[lessrest/filnixpkgs](https://github.com/lessrest/filnixpkgs), which adds only
the platform definition and gnu-config support.

Because Fil-C is a cross target, nixpkgs does the dependency resolution. Build
tools such as Perl, CMake, Meson and Python still run natively. Everything
that ends up in a runtime closure is compiled with Fil-C and linked against
the same Fil-C glibc. Porting a library therefore ports it for every package
that depends on it: `python3.withPackages (ps: [ ps.pycairo ])` also builds
cairo, fontconfig, freetype, libpng, glib and the X11 client libraries with
Fil-C.

The flake exports `legacyPackages.x86_64-linux.pkgsFilc`, and
`overlays.default` if you want to build your own package set.

### Ports

Most C code builds unchanged. The rest gets the smallest adjustment that
works, declared in `ports.nix` with a small DSL from `ports/default.nix`:

``` nix
(for pkgs.zlib [
  (pin "1.4" "sha256-At0Vl4NnenScBK290CtVuKK8x+BU9Rt2tUkZmpFq1YQ=")
  # The new release already includes these fixes.
  (skipPatch "export-variable.patch")
  (skipPatch "cve-2026-85091.patch")
  (patch ./ports/patch/zlib-1.4.patch)
])
```

The helpers pin versions, apply patches, adjust C/configure/CMake/Meson flags,
and skip tests that probe unsupported behavior, recording the reason for each
skip. `ports/overlay.nix` turns the list into an overlay. Python and Ruby
extensions have their own lists in `pyports.nix` and `rubyports.nix`.

Upstream Fil-C ports software by vendoring whole source trees. `ports/patch/`
holds those changes extracted as patches against the release tarballs, so they
apply to nixpkgs' own sources. The extraction revision is pinned separately
from the compiler in `ports/upstream.json`; see [docs/upstream-updates.md](docs/upstream-updates.md).

## Status

You can [try any Nixpkgs attribute](docs/porting.md#try-a-package-outside-the-ports-list)
through `pkgsFilc`. Wget, Lynx, qrencode and OptiPNG built without
Filnix-specific recipes. The [interpreter examples](docs/porting.md#bundle-an-interpreter-with-extensions)
show how to select native extensions and get their Fil-C dependencies.

The [campaign records](https://filnix.org/#campaigns) show which targets
Nix built, which were already in the store and which failed or timed out
at specific revisions. [Campaigns](docs/campaigns.md) explains how we
choose the targets and what a successful result means.

## Binary cache

`cachix use filc` gives you prebuilt outputs for the toolchain and for
everything the campaign has built. A cached output only shows that a package
built. It does not show that its tests pass. These binaries are provided for
fun, without warranty and without any security audit.

## Development

``` bash
nix develop               # formatting and Nix tooling
nix develop .#world       # a shell with filcc and many Fil-C libraries
nix flake check           # focused runtime tests under tests/
```

The rest of the repository contains experiments built on top of the toolchain:
demos, VM and container images, an Emacs build, campaign infrastructure, and
porting notes. The notes live in [docs/](docs/).
