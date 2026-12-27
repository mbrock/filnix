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

## Try a package outside the ports list

The [ports list](../ports.nix) records changes to Nixpkgs. You can ask
`pkgsFilc` for a package even if the list never mentions it. Nix evaluates
the existing recipe for the Fil-C target and follows its dependencies.
From a Filnix checkout, try building a text browser and using it to read
this guide.

```sh
nix build -L .#pkgsFilc.lynx
nix shell .#pkgsFilc.wget .#pkgsFilc.lynx
wget -qO- https://filnix.org/docs/porting.html | lynx -dump -stdin
exit
```

We tried this on x86-64 Linux at
[43cf13d8](https://github.com/mbrock/filnix/tree/43cf13d87690fd82bea8b0c8efecae1c4f5ab536).
Wget fetched the guide over HTTPS and Lynx rendered it. Neither program
needed a Filnix recipe. Wget linked against OpenSSL, PCRE2, zlib and
libidn2, which in turn linked against libunistring. Nix built libunistring
for Fil-C without a package-specific port, too. Wget still gets the
patches Nixpkgs normally applies to it.

We also ran the following commands to make the QR code on the home page.
The patch lists for both programs were empty. Both used the existing
Fil-C port of libpng.

```sh
nix shell .#pkgsFilc.qrencode .#pkgsFilc.optipng
qrencode -o guide.png --foreground=13293a https://filnix.org/docs/porting.html
optipng -quiet guide.png
exit
```

Substitute another attribute in the build command. If the build stops,
look for the first failing derivation. A change to a shared library can
unblock other programs that use it. If the build succeeds, exercise the
feature you care about. Some configure scripts silently disable optional
features when cross-compiling.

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

## Bundle an interpreter with extensions

Suppose an existing web service takes orders from an XML feed, stores
them in SQLite or draws charts. Keep the application code and try a
different interpreter environment first. Choose the native extensions in
Nix so the interpreter, its modules and their C libraries share the Fil-C
ABI. Installing a binary wheel or copying a native extension from the old
environment would bypass that selection.

Here is a separate `flake.nix` with independent outputs. Nix only builds
the one you ask for and its dependencies.

```nix
{
  inputs.filnix.url = "github:mbrock/filnix";

  outputs = { filnix, ... }:
    let fil = filnix.legacyPackages.x86_64-linux.pkgsFilc;
    in {
      packages.x86_64-linux = {
        charts = fil.python3.withPackages (ps: [ ps.pycairo ]);
        orders = fil.ruby.withPackages (gems: [ gems.sqlite3 ]);
        feed = fil.perl.withPackages (ps: [ ps.XMLLibXML ]);
        images = fil.php.withExtensions ({ all, ... }: [ all.gd ]);
        parser = fil.lua5.withPackages (ps: [ ps.lpeg ps.luafilesystem ]);
      };
    };
}
```

These are small checks for the native calls. Run them in the directory
containing that flake.

```sh
nix shell .#charts -c python3 -c 'import cairo; cairo.ImageSurface(cairo.FORMAT_ARGB32, 32, 32).write_to_png("chart.png")'
nix shell .#orders -c ruby -rsqlite3 -e 'p SQLite3::Database.new(":memory:").get_first_value("select 42")'
nix shell .#feed -c perl -MXML::LibXML -e 'print XML::LibXML->load_xml(string => q{<order id="42"/>})->findvalue(q{/order/@id}), "\n"'
```

At the revision above, Python wrote a PNG, Ruby returned the result of the
SQL query and Perl returned the order ID. We checked `/proc/self/maps` in
each process after loading the extension. For example, Python mapped the
Pycairo module, Cairo, Pixman, FreeType, libpng, zlib and the Fil-C runtime.
Only Pycairo appears in the list we gave Nix.

For PHP and Lua, try these checks.

```sh
nix shell .#images -c php -r 'imagepng(imagecreatetruecolor(32,32), "image.png");'
nix shell .#parser -c lua -e 'assert(require("lpeg").P("a"):match("a")); print(require("lfs").currentdir())'
```

We ran GD on a prebuilt Fil-C PHP 8.5 distribution, which already includes
it. We evaluated the smaller GD selection and the Lua environment above.
The Lua build reached our time limit while building CMake, before the
modules ran.

For a service, put its startup command and interpreter in the same Nix
package and run a representative request against test data. Exercise the
database driver, image formats and plugins it actually uses. A separate
database server remains a separate port. Fil-C checks memory accesses
inside the rebuilt process. The application still needs its usual tests
for authentication, input validation and other application logic.

The repository keeps [Python overrides](../pyports.nix),
[Ruby gem recipes](../rubyports.nix), [Perl module overrides](../ports/perl-modules.nix)
and [PHP extension tests](php-extensions.md) alongside the general ports.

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
