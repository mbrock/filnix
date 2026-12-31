# Fil-C NixOS and finix

filnix's product is a whole system whose `pkgs` is the Fil-C package set.
NixOS and finix modules take their programs from `pkgs`, so systemd or finit,
PAM, D-Bus, OpenSSH, the shell and every service you enable are memory-safe
Fil-C builds without being named anywhere. The kernel, the bootloader and a
short list of exceptions stay native, and you can add your own.

One module does it for both operating systems: `nixosModules.default` and
`finixModules.default` are thin wrappers ([nixos/default.nix](../nixos/default.nix),
[finix/default.nix](../finix/default.nix)) around one core,
[lib/filc-system.nix](../lib/filc-system.nix).

## Trying it

The quickest way in is the base image, [nixos/base.nix](../nixos/base.nix):

```sh
nix run github:mbrock/filnix#nixos-vm      # with Nix, on x86-64 Linux
```

or the compressed qcow2 from a [release](https://github.com/mbrock/filnix/releases),
without Nix:

```sh
qemu-system-x86_64 -enable-kvm -m 2048 -nographic \
  -drive file=filnix-nixos-v….qcow2,if=virtio \
  -nic user,model=virtio-net-pci,hostfwd=tcp:127.0.0.1:2222-:22
```

It boots with BIOS and GRUB and logs `demo` in on the console and the
serial line; `demo` has sudo without a password. SSH takes keys only: add
yours to `users.users.demo.openssh.authorizedKeys.keys` in
`/etc/nixos/configuration.nix`. `/etc/nixos` is a flake pinned to the filnix
revision the image was built from, with filc.cachix.org as a substituter,
so `sudo nixos-rebuild switch` downloads instead of compiling the Fil-C
world. Give the machine at least 2 GiB of memory. `nix run .#nixos-vm`
keeps its changes in `./filnix-nixos.qcow2`, an overlay on the image in the
store; delete it to start over.

The image is `packages.x86_64-linux.nixos-image`, about 1.5 GB compressed.
Its disk image tools (rsync, parted, e2fsprogs, lkl, qemu-img) are native,
since Nixpkgs' make-disk-image takes them from `pkgs`, which is Fil-C here.
The campaign builds it with the rest of `scripts/ci-outputs.txt`, and
`checks.x86_64-linux.nixos-image-boot` boots that exact file with
`-snapshot` ([nixos/image-boot.py](../nixos/image-boot.py)): it waits for the
serial autologin, then checks that PID 1 and the shell map libpizlo, that no
unit failed, that `filc-ps` passes, that sshd takes keys only, and that the
flake and the cache are there. A release substitutes the image, never
builds it, and boots it again when the runner has KVM.

On EC2, each release registers a public AMI in eu-central-1 from
`packages.x86_64-linux.nixos-ami` ([nixos/amazon.nix](../nixos/amazon.nix));
its ID is in the release notes. Root logs in with the instance's key pair.
https://filc.less.rest runs `nixosConfigurations.demo-wiki` on it: MediaWiki
on Fil-C PHP-FPM and lighttpd. [docs/aws.md](aws.md) covers both.

## Using it

```nix
{
  inputs.filnix.url = "github:mbrock/filnix";

  outputs = { filnix, ... }: {
    nixosConfigurations.host = filnix.lib.nixosSystem {
      modules = [
        {
          # Packages to keep native, picked from the native package set.
          filc.native = native: { inherit (native) tailscale ripgrep; };
        }
        ./configuration.nix
      ];
    };
  };
}
```

`filnix.lib.nixosSystem` is Nixpkgs' `nixosSystem` with the module imported
and `filc.enable = true`, using the NixOS modules of filnix's pinned Nixpkgs.
The Fil-C packages are built and tested against that pin (systemd's port
above all), so take the modules from it too. To use the module in another
evaluation, import `filnix.nixosModules.default` and set `filc.enable`.

Add the binary cache, or the first build compiles the Fil-C world:

```ini
extra-substituters = https://filc.cachix.org
extra-trusted-public-keys = filc.cachix.org-1:8rA7kXyu1HaJuMTsAKfA9fU/+r8YtLv5KiZ5hfDNZMk=
```

| Option | Meaning |
| --- | --- |
| `filc.enable` | `pkgs` becomes the Fil-C package set |
| `filc.system` | `x86_64-linux` (default) or `aarch64-linux` |
| `filc.native` | a function from the native package set to the packages to keep native, such as `native: { inherit (native) tailscale; }`; a name the native set lacks fails evaluation |
| `filc.nativePackages` | the native package set; default filnix's Nixpkgs, imported natively. Your own Nixpkgs works too, with its cache hits |
| `filc.nativeNix` | whether Nix is the native build (default `true`); the Fil-C Nix cannot sandbox builds |
| `filc.packages` | the resulting package set, which is also `pkgs` (read only) |

There are no per-service or per-tool switches. If a service needs a fix to
work as Fil-C, the fix goes in its port, where every system gets it.

## What stays native

A process is either all Fil-C or all native: a Fil-C program can't load a
native library, and a native program can't load a Fil-C one. So every
exception is a whole package, taken from native Nixpkgs. These are built in,
from [lib/native-exceptions.nix](../lib/native-exceptions.nix):

<!-- native-exceptions -->
| Package | NixOS | finix | Why |
| --- | --- | --- | --- |
| `glibc` | ✓ | ✓ | Only the setuid wrappers use it, for a header from its source. Fil-C programs get their libc from the Fil-C sysroot. |
| `linuxKernel` | ✓ | ✓ | Fil-C cannot build the kernel. |
| `linuxPackages` | ✓ | ✓ | The kernel and its modules. |
| `linuxPackages_latest` | ✓ | ✓ | The kernel and its modules. |
| `nix` | ✓ | ✓ | Unless `filc.nativeNix = false`. The Fil-C Nix works but cannot sandbox builds: Fil-C has no namespaces or seccomp. |
| `pkgsStatic` | ✓ | ✓ | The setuid wrappers are small static programs. Fil-C does not link statically, and a static set derived from the Fil-C one recurses. |
| `OVMF` | ✓ |  | UEFI firmware for VMs (`virtualisation.useEFIBoot`, libvirt). |
| `bubblewrap` | ✓ |  | The kernel refuses `unshare(CLONE_NEWUSER)` to a multithreaded process, and a Fil-C process always has the runtime's threads. |
| `conmon` | ✓ |  | Runs crun for podman, inside its user namespace. |
| `crun` | ✓ |  | Makes user namespaces for containers, as bubblewrap does. |
| `grub2` | ✓ |  | The bootloader runs before any userland, and its package holds the boot images as well as the tools that install them. |
| `kexec-tools` | ✓ |  | kexec loads a kernel together with its purgatory, freestanding code that runs between the two kernels. |
| `lkl` | ✓ |  | The kernel as a library; NixOS writes disk images with it (`vmWithBootLoader`). |
| `memtest86plus` | ✓ |  | A boot payload: it runs in place of an operating system (`boot.loader.*.memtest86`). |
| `passt` | ✓ |  | Rootless container networking; it isolates itself in a user namespace. |
| `efibootmgr` |  | ✓ | limine's install hook uses it to manage EFI boot entries. |
| `limine` |  | ✓ | The bootloader runs before any userland. |
| `sbctl` |  | ✓ | Go; limine's install hook uses it for secure boot. |
| `userborn` |  | ✓ | Rust; finix creates users and groups with it during activation. |
<!-- /native-exceptions -->

The table is generated; `checks.x86_64-linux.native-exceptions-table` fails
when it and the data differ. The module asserts that every built-in name
exists in the native set, so a rename in Nixpkgs fails evaluation instead of
silently building the Fil-C package.

The table describes x86-64. NixOS builds `nixos-init`, `makeInitrdNGTool`,
`switch-to-configuration-ng` and `fish` with Fil-Rust. On AArch64 these
four packages stay native because Fil-Rust targets x86-64 only.

For a package that uses `rustPlatform.buildRustPackage`, start a port with
`prev.example.override { rustPlatform = final.filRustPlatform; }` in an
overlay. Cargo builds proc macros and build scripts natively. Fil-Rust
compiles target crates and links them against the system's Fil-C libraries.
Run the resulting program before adding it to the profile: crates that
issue raw system calls may need patches.

The package set refuses unported Rust and Go packages at
evaluation time ([lib/block-rust-go.nix](../lib/block-rust-go.nix)), and the
error says how to keep one native:

```
error: Refusing to evaluate package 'ripgrep-15.1.0' … because it has problems:
- filc (kind "broken"): This package does not use Fil-Rust. Take the native build instead, with filc.native = native: { inherit (native) ripgrep; }; in your system's configuration, or leave it out.
```

Servers whose processes share memory that holds pointers are refused the
same way: the PostgreSQL server and nginx. Fil-C keeps each pointer's
capability in its process's own shadow memory, so a pointer that one
process stores in shared memory has no capability in another. Keep them
native with `filc.native`, or use lighttpd as the Fil-C web server. Their
client libraries, such as libpq, are separate packages and stay Fil-C. Take `postgresql_17` (or whichever
version the module picks) with `filc.native`; libpq, the client library that
PHP and others link, is a separate package and is Fil-C.

The adapter only touches `meta`, so derivations hash the same as in plain
`pkgsFilc`. Haskell (cachix, pandoc) and Zig (ghostty) are not detected;
name them in `filc.native` too.

## What is Fil-C here?

`filc-ps`, installed by the module, checks the negative: every running
process must map libpizlo, the Fil-C runtime, unless its program is in the
closure of an allowed native exception (or is a setuid wrapper). It prints
each process and exits 1 if any other native process runs. Run it as root:
other users' memory maps are unreadable otherwise, and it exits 2.

```
$ sudo filc-ps
Fil-C         1  /nix/store/…-systemd-x86_64-unknown-linux-gnufilc0-260.4/lib/systemd/systemd
Fil-C      1215  /nix/store/…-systemd-x86_64-unknown-linux-gnufilc0-260.4/lib/systemd/systemd-journald
Fil-C      2808  /nix/store/…-dbus-x86_64-unknown-linux-gnufilc0-1.16.2/bin/dbus-daemon
Fil-C      4063  /nix/store/…-openssh-x86_64-unknown-linux-gnufilc0-10.5p1/bin/sshd
native     4204  /nix/store/…-nix-2.34.8/bin/nix
15 Fil-C, 1 allowed native, 0 not allowed, 0 unreadable
```

`filc-audit` ([lib/filc-audit.sh](../lib/filc-audit.sh), also
`packages.<system>.filc-audit`) looks at files instead of processes: it
classifies every ELF file in a closure by its program headers and dynamic
section. A Fil-C executable names the Fil-C loader (`ld-fil1-*.so`) as its
interpreter, and a Fil-C executable or library needs `libpizlo.so`. That is
what the loader acts on, so a native program that merely contains those names
is not counted as Fil-C. The runtime underneath (libpizlo, the loader and its
yolo glibc) is counted apart, as are kernel modules.

```sh
nix run .#filc-audit -- /run/current-system
nix run .#filc-audit -- --paths store-paths --allow expected-native-paths
```

With `--allow`, native files outside the listed store paths are marked
`UNEXPECTED` and the exit status is 1. The audit also catches packages built
by the Fil-C stdenv that came out native: filcc has no target prefix, so a
build that runs plain `cc` can pick up the build platform's compiler.

## What you give up

| Where | Cost | Why |
| --- | --- | --- |
| everywhere | CPU time is 1.5× to 4× that of the native build, and memory use is higher | bounds checks and the garbage collector |
| memory | give a machine at least 2 GiB (t3.small or larger on EC2) | the Fil-C userland with systemd needs it |
| Unported Rust and Go | Keep them native with `filc.native`. | Rust packages need Fil-Rust. Go has no Fil-C target. |
| Nix | the default native Nix sandboxes builds; the Fil-C one cannot | Fil-C has no namespaces or seccomp |
| NSS | names resolve from `/etc` files only: no nscd, nss-systemd or myhostname, so DynamicUser names show as numbers, and activation prints a harmless nscd error | the Fil-C glibc has no nscd, and nsncd is Rust |
| D-Bus | dbus-daemon instead of dbus-broker | dbus-broker's port is not done |
| QEMU guest agent | none | the full QEMU does not build with Fil-C yet |
| PHP-FPM | each worker grows to about 150-250 MB | the garbage collector keeps more memory alive |
| mod_ldap's shared cache | Fil-C Apache ignores `LDAPSharedCacheSize` with a warning; each process keeps its own LDAP cache | the shared cache holds pointers (the port moved mod_auth_digest's to offsets instead) |
| multi-process servers that share pointers | the PostgreSQL server and nginx stay native with `filc.native`; lighttpd and Apache are Fil-C web servers | a pointer's capability lives in its process's shadow memory, so a pointer stored in memory shared with another process has none there |
| IO priority | `IOSchedulingClass=` and `IOSchedulingPriority=` are unset for every service, which runs at the default priority | the Fil-C runtime has no `ioprio_set` wrapper, so systemd gets `ENOSYS` and the unit failed (logrotate did) |
| systemd sandboxing | `PrivateUsers=` is off for every service | systemd sets it up with `unshare(CLONE_NEWUSER)`, which the kernel refuses a multithreaded process, and the Fil-C runtime always runs threads |
| updates | packages follow filnix's Nixpkgs pin, not your channel | they are built and cached against that pin |

[docs/nixos-userland.md](nixos-userland.md) is the running record of what it
took to get here and of what is still open.

## One Fil-C daemon on a stock NixOS

The module makes the whole system Fil-C; there is no module support for
mixing. A single service's package option can still point at a Fil-C build:

```nix
services.tor.package = filnix.legacyPackages.x86_64-linux.pkgsFilc.tor;
```

That works for daemons that load no plugins from the rest of the system. A
Fil-C program can't load the native system's PAM or NSS modules, so this is
not for sshd, login or anything that authenticates users through PAM, and
user and host lookups see `/etc` files only. Nothing checks it for you.

## finix

[finix](finix.md) is the same module on a smaller, systemd-free distribution:
finit as PID 1, and the same option names.

## A NixOS without setuid wrappers

Skye Soss suggested running a whole system with `NoNewPrivileges`. His
[defused](https://github.com/Skyb0rg007/defused) lets a FUSE client ask a
service to mount a filesystem without becoming root. We tried the same
division of work for system administration with systemd's `run0` and polkit.
The experiment does not install or require FUSE.

```sh
nix build .#nixosTests.no-new-privileges -L
```

The [VM](../tests/nixos/no-new-privileges.nix) lets Alice log in on the
console and Bob log in over SSH. Alice can ask systemd to start a root
process. Her shell stays Alice's. Bob cannot make the same request, even
though both shells have the same kernel restriction. The difference is a
polkit rule that gives the VM's `wheel` group passwordless control of system
units. Treat that permission as root access.

The [experimental module](../nixos/no-new-privileges.nix),
`nixosModules.noNewPrivileges`, sets `no_new_privs` before the initrd starts
systemd. Linux preserves the flag across fork and exec. Executing a file
can no longer grant privileges through setuid, setgid or file capabilities.
Processes retain the authority they already have. Run `filc-nnp` as root to
check the flag on each visible userspace thread, including PID 1.

Skye suggested setting `NoNewPrivileges=yes` in `system.conf`. We tried it
in both stages of boot. Before `/proc` is mounted, Fil-C can start systemd
on a new thread and leave the original thread asleep. Linux sets the flag
per thread. The manager and its children had the flag, but the sleeping
thread did not. Checking after switch-root missed the difference. The
module therefore keeps `setpriv` before systemd, and the VM checks PID 1's
threads in the initrd too. For the distribution-wide work, see Thorsten
Kukuk's [Making NoNewPrivs the default](https://cfp.all-systems-go.io/all-systems-go-2026/talk/CG9K7H/).

**Try this in a VM first.** The module disables sudo and NixOS wrappers.
It does not install the test's polkit rule or provide another route to root.
Arrange administrative access before booting it. Switching a running system
cannot set the flag on PID 1, and removing the module takes a reboot to
clear the flag. The default images still use sudo.

## VM tests

`nixosTests.userland` ([tests/nixos/userland.nix](../tests/nixos/userland.nix))
boots a whole Fil-C NixOS, logs in on the console through the Fil-C PAM,
checks that PID 1, journald, udevd, logind, D-Bus, sshd and the login shell map
libpizlo, and runs `filc-ps`, which must pass and must fail once a native
program outside the exceptions runs.

`nixosTests` ([tests/nixos](../tests/nixos/default.nix)) also runs Nixpkgs'
own tests of services with the module on every node, then `filc-ps` on every
machine still up, so a test passes only when no native process outside the
exceptions ran.

| Test | Kept native in it |
| --- | --- |
| `userland`, `no-new-privileges`, `lighttpd`, `apache`, `bind`, `openssh`, `mosquitto`, `redis`, `php-lighttpd`, `mediawiki-sqlite`, `first-switch` | nothing |
| `unbound` | knot-dns, for its client kdig |
| `mediawiki-nohttpd` | MariaDB |
| `tor` | Caddy (Go) for its hidden service, arti (Rust) as a client |
| `php-fpm` | nginx |
| `mediawiki-nginx` | nginx, MariaDB |
| `wordpress` | Caddy, nginx, MariaDB |
| `dokuwiki` | Caddy, nginx |
| `mediawiki-mysql` | MariaDB |
| `mediawiki-postgresql` | the PostgreSQL server |
| `nextcloud-basic` | nginx, notify_push (Rust), davfs2 (the WebDAV client) |
| `nextcloud-with-mysql-and-memcached` | nginx, notify_push, davfs2, MariaDB |
| `nextcloud-with-postgresql-and-redis` | nginx, notify_push and its test client, davfs2, the PostgreSQL server |
| `demo-wiki` | lego and minica (Go), as on the machine |

Each node gets 2 GiB of memory (4 GiB for Nextcloud and the demo wiki),
so a test with five nodes wants 10 GiB.

```sh
nix build .#nixosTests.userland -L          # needs the kvm system feature
nix build .#nixosTests.lighttpd.driver       # or run the driver yourself:
mkdir out && ./result/bin/nixos-test-driver -o out
```

Without KVM, the driver falls back to QEMU's emulation, which works but is
slow.
