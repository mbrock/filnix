# The packages a Fil-C system always takes from native Nixpkgs, with the
# operating systems that need each one and why. A process is either all
# Fil-C or all native, so each exception is a whole package.
#
# lib/filc-system.nix asserts that every name exists in the native package
# set, so a rename in Nixpkgs fails evaluation. The table in docs/nixos.md
# is generated from this file (tests/native-exceptions-table.nix).
system:
let
  both = [
    "nixos"
    "finix"
  ];
  nixos = [ "nixos" ];
  finix = [ "finix" ];
  rust = {
    os = nixos;
    why = "Fil-Rust targets x86_64-linux only.";
  };
in
{
  linuxKernel = {
    os = both;
    why = "Fil-C cannot build the kernel.";
  };
  linuxPackages = {
    os = both;
    why = "The kernel and its modules.";
  };
  linuxPackages_latest = {
    os = both;
    why = "The kernel and its modules.";
  };
  pkgsStatic = {
    os = both;
    why = "The setuid wrappers are small static programs. Fil-C does not link statically, and a static set derived from the Fil-C one recurses.";
  };
  glibc = {
    os = both;
    why = "Only the setuid wrappers use it, for a header from its source. Fil-C programs get their libc from the Fil-C sysroot.";
  };
  nix = {
    os = both;
    why = "Unless `filc.nativeNix = false`. The Fil-C Nix works but cannot sandbox builds: Fil-C has no namespaces or seccomp.";
  };

  grub2 = {
    os = nixos;
    why = "The bootloader runs before any userland, and its package holds the boot images as well as the tools that install them.";
  };
  kexec-tools = {
    os = nixos;
    why = "kexec loads a kernel together with its purgatory, freestanding code that runs between the two kernels.";
  };
  OVMF = {
    os = nixos;
    why = "UEFI firmware for VMs (`virtualisation.useEFIBoot`, libvirt).";
  };
  lkl = {
    os = nixos;
    why = "The kernel as a library; NixOS writes disk images with it (`vmWithBootLoader`).";
  };
  bubblewrap = {
    os = nixos;
    why = "The kernel refuses `unshare(CLONE_NEWUSER)` to a multithreaded process, and a Fil-C process always has the runtime's threads.";
  };
  crun = {
    os = nixos;
    why = "Makes user namespaces for containers, as bubblewrap does.";
  };
  conmon = {
    os = nixos;
    why = "Runs crun for podman, inside its user namespace.";
  };
  passt = {
    os = nixos;
    why = "Rootless container networking; it isolates itself in a user namespace.";
  };

  limine = {
    os = finix;
    why = "The bootloader runs before any userland.";
  };
  sbctl = {
    os = finix;
    why = "Go; limine's install hook uses it for secure boot.";
  };
  efibootmgr = {
    os = finix;
    why = "limine's install hook uses it to manage EFI boot entries.";
  };
  userborn = {
    os = finix;
    why = "Rust; finix creates users and groups with it during activation.";
  };
}
// (
  if system == "x86_64-linux" then
    {
      memtest86plus = {
        os = nixos;
        why = "A boot payload: it runs in place of an operating system (`boot.loader.*.memtest86`).";
      };
    }
  else
    {
      fish = rust;
      nixos-init = rust;
      makeInitrdNGTool = rust;
      switch-to-configuration-ng = rust;
    }
)
