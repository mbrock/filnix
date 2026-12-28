# Native programs on a Fil-C NixOS that need more than their own package:
# the systemd-boot installer.
{ filnix }:
{
  config,
  lib,
  pkgs,
  modulesPath,
  ...
}:
let
  cfg = config.filc;
  native =
    if cfg.nativePackages != null then cfg.nativePackages else filnix.lib.${cfg.system}.nativePackages;
  isNative = p: !(p.stdenv.hostPlatform.isFilc or false);
in
{
  # NixOS installs systemd-boot with bootctl and the EFI binaries from
  # config.systemd.package. The Fil-C systemd has no EFI binaries (they run
  # in firmware, before any userland), so `nixos-rebuild boot` failed with
  # "Failed to resolve path .../lib/systemd/boot/efi". The bootloader stays
  # native, as GRUB does: the same module, seeing native systemd in its
  # place. The running system's systemd stays Fil-C.
  disabledModules = [ "system/boot/loader/systemd-boot/systemd-boot.nix" ];
  imports = [
    (
      # pkgs is named so the module system passes it on in args
      { config, pkgs, ... }@args:
      import "${modulesPath}/system/boot/loader/systemd-boot/systemd-boot.nix" (
        args
        // {
          config =
            if config.filc.enable then
              config
              // {
                systemd = config.systemd // {
                  package = native.systemd;
                };
              }
            else
              config;
        }
      )
    )
  ];
}
