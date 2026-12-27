# Building and porting packages with Filnix

Filnix exposes a Nixpkgs package set called `pkgsFilc`. Nixpkgs treats
Fil-C as a cross-compilation target even when you build and run the program
on the same x86-64 Linux machine. That distinction lets the build use a
native CMake while the executable links against a Fil-C build of zlib.

## Try a package

With Nix flakes enabled on x86-64 Linux, you can run a query in a temporary
SQLite database. The [binary cache](binary-caches.md) can save you a compiler
build.

```sh
nix shell github:mbrock/filnix#pkgsFilc.sqlite -c sqlite3 :memory: 'select sqlite_version();'
```

You can also [use one daemon on stock NixOS](nixos.md#one-fil-c-daemon-on-a-stock-nixos)
if it can run with its own libraries. Keep the boundary between processes.
For example, a native client can talk to a Fil-C DNS server over the network,
but the server cannot load a native plugin. The [NixOS module](nixos.md)
changes the package set for the whole machine.

## Build your own package

Put the following files in a new directory outside the Filnix checkout.
The program prints the version of the zlib it actually loads. Save it as
`version.c`.

```c
#include <stdio.h>
#include <zlib.h>

int main(void) {
    puts(zlibVersion());
    return 0;
}
```

Save the package definition as `flake.nix`. The two input lists show which
programs run during the build and which libraries go into the target.

```nix
{
  inputs.filnix.url = "github:mbrock/filnix";

  outputs = { filnix, ... }:
    let
      fil = filnix.legacyPackages.x86_64-linux.pkgsFilc;
    in {
      packages.x86_64-linux.default = fil.stdenv.mkDerivation {
        pname = "zversion";
        version = "1";
        src = ./.;
        nativeBuildInputs = [ fil.buildPackages.pkg-config ];
        buildInputs = [ fil.zlib ];
        buildPhase = ''
          $CC version.c -o zversion $($PKG_CONFIG --cflags --libs zlib)
        '';
        installPhase = "install -Dm755 zversion $out/bin/zversion";
      };
    };
}
```

```sh
nix build -L
./result/bin/zversion
nix path-info -r ./result | grep zlib
```

Keep `flake.lock` with the sources so that another developer or agent gets
the same Filnix revision and Nixpkgs inputs. In a Git checkout, add the new
source files to the index before building so Nix sees them.

## Give an agent a port

A good task names the package, a test that uses it and the evidence you want
back. For example, when updating [BIND](https://filnix.org/fil-bind/) in a
Filnix checkout, you might ask an agent to do the following.

> Build BIND with Fil-C at this revision. If it fails, reproduce the first
> failing dependency and make the smallest change that fixes it. Keep the
> existing tests enabled. Serve a signed zone and validate it with a second
> server. Report the patch, commands, results and any tests you could not run.

Start from the repository root on x86-64 Linux.

```sh
git rev-parse HEAD
./scripts/query-package.sh bind
nix build -L .#pkgsFilc.bind
nix shell .#pkgsFilc.bind -c named -v
```

The query shows the original Nixpkgs inputs and flags. Compare those with
the recipe in [ports.nix](../ports.nix). If a dependency fails, use
`nix log` with the failing derivation path from the build output. Fixing a
library in the overlay makes the fix available to every consumer. If you
add a new patch, run `git add` on it before retrying the build.

## How a port works

The [port helpers](../ports/default.nix) describe changes to an existing
Nixpkgs recipe. Here is a shortened version of the BIND entry.

```nix
(for pkgs.bind [
  (configure "--sysconfdir=/etc/bind")
  (patch ./patches/bind-mempool-no-freelist.patch)
  (patch ./patches/bind-qp-node-pointer.patch)
])
```

The first patch frees objects when BIND returns them to its memory pool.
Otherwise a stale pointer could still refer to a live, recycled object.
The [second patch](https://github.com/mbrock/filnix/blob/main/patches/bind-qp-node-pointer.patch)
keeps a pointer intact in BIND’s DNS lookup tree. Splitting it into integer
halves had preserved the address but lost the capability that Fil-C checks.

The full recipe also pins the source, reduces temporary allocations and
records the unit tests that rely on replacing library functions at link time.
The [overlay](../ports/overlay.nix) applies the recipe when Nixpkgs builds
BIND. Look in [ports/patch](https://github.com/mbrock/filnix/tree/main/ports/patch)
for patches extracted from upstream Fil-C, [patches](https://github.com/mbrock/filnix/tree/main/patches)
for local work and [the porting notes](filc-findings.md) for recurring problems.

## Test the installed program

A version string tells you the loader worked. The
[distribution test](https://github.com/mbrock/filnix/tree/main/packages/bind-dist/test)
starts servers, checks DNSSEC validation, transfers a zone and sends a signed
update. Run it with Podman and the indicated container images. The separate
[NixOS VM test](nixos.md#vm-tests) needs a builder with KVM.

```sh
nix build .#bind-dist -o result-bind
packages/bind-dist/test/run.sh result-bind debian:13 alpine:3
nix build -L .#nixosTests.bind
```

Record these results separately. A [build campaign](campaigns.md) can find
an output already in the store even if nobody ran the container or VM test
during that campaign.
