# Native programs on a Fil-C NixOS that need more than their own package:
# the systemd-boot installer, and PAM for programs that are native.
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

  options.filc.nativePam = lib.mkOption {
    type = lib.types.attrsOf lib.types.str;
    default = { };
    example = {
      gdm-password = "gdm-password";
      gdm-login = "login";
    };
    description = ''
      pam.d files that native programs read, each mapped to the PAM service
      whose rules it takes, with native modules in place of Fil-C ones. A
      native program cannot load Fil-C PAM modules ("PAM unable to dlopen",
      then "Module is unknown"). GDM's services and sudo-rs's (sudo, and su
      when sudo-rs provides it) are added when those are native.
    '';
  };

  config = lib.mkIf cfg.enable {
    filc.nativePam = lib.mkMerge [
      # GDM needs libunwind (through Mesa), which is unsupported, so it is
      # native when used. Its services include a native copy of `login`.
      (lib.mkIf (config.services.displayManager.gdm.enable && isNative pkgs.gdm) {
        gdm-autologin = "gdm-autologin";
        gdm-fingerprint = "gdm-fingerprint";
        gdm-launch-environment = "gdm-launch-environment";
        gdm-password = "gdm-password";
        gdm-login = "login";
      })
      # sudo-rs is Rust, and so is the su it installs
      (lib.mkIf (config.security.sudo-rs.enable && isNative config.security.sudo-rs.package) (
        {
          sudo = "sudo";
          sudo-i = "sudo-i";
        }
        // lib.optionalAttrs
          (lib.hasPrefix "${config.security.sudo-rs.package}/" (config.security.wrappers.su.source or ""))
          {
            su = "su";
            su-l = "su-l";
          }
      ))
    ];

    # A copy made under another name (gdm-login from login) is included in
    # its place. The build fails if a Fil-C module is left in one; programs
    # a module runs (pam_xauth's xauth) may stay Fil-C.
    environment.etc =
      let
        copies = lib.filterAttrs (name: from: name != from) cfg.nativePam;
        includes = lib.concatMap (s: [
          "include ${s} "
          "substack ${s} "
        ]);
        toNative =
          builtins.replaceStrings
            (
              [
                "${pkgs.linux-pam}/"
                "${pkgs.fprintd}/"
                "${config.systemd.package}/"
                "${pkgs.util-linux.lastlog}/"
              ]
              ++ includes (lib.attrValues copies)
            )
            (
              [
                "${native.linux-pam}/"
                "${native.fprintd}/"
                "${native.systemd}/"
                "${native.util-linux.lastlog}/"
              ]
              ++ includes (lib.attrNames copies)
            );
        nativePam =
          name: from:
          native.runCommand "pam.d-${name}"
            {
              text = toNative config.security.pam.services.${from}.text;
              passAsFile = [ "text" ];
            }
            ''
              if grep -n "gnufilc[^ ]*/lib/security/" "$textPath"; then
                echo "pam.d/${name} still loads Fil-C PAM modules" >&2
                exit 1
              fi
              cp "$textPath" $out
            '';
      in
      lib.mapAttrs' (
        name: from: lib.nameValuePair "pam.d/${name}" { source = lib.mkForce (nativePam name from); }
      ) cfg.nativePam;
  };
}
