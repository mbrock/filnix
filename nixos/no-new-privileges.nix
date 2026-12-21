# Skye Soss's defused lets a user request a privileged operation without
# gaining privileges at exec. This experiment applies that constraint to
# the entire process tree that starts with the NixOS initrd.
{
  config,
  lib,
  pkgs,
  ...
}:
let
  initrd = config.boot.initrd.systemd;
  setpriv = "${lib.getBin pkgs.util-linux}/bin/setpriv";
  systemd = "${initrd.package}/lib/systemd/systemd";
in
{
  security.enableWrappers = false;
  security.sudo.enable = false;
  environment.systemPackages = [
    (pkgs.writeShellScriptBin "filc-nnp" ''
      export LC_ALL=C
      ${pkgs.gawk}/bin/awk -f ${./filc-nnp.awk} /proc/[0-9]*/task/*/status
    '')
  ];

  # Nixpkgs points pam_unix at the setuid wrapper. Login already runs as
  # root, so it can use the ordinary helper in the store instead.
  security.pam.package = pkgs.pam.overrideAttrs (old: {
    postPatch = old.postPatch + ''
      substituteInPlace modules/module-meson.build \
        --replace-fail "'/run/wrappers/bin/unix_chkpwd'" "sbindir / 'unix_chkpwd'"
    '';
  });
  boot.initrd.systemd = {
    storePaths = [
      setpriv
      systemd
      pkgs.runtimeShell
    ];
    # Before /proc is mounted, Fil-C can start systemd on a second thread
    # and park the original one. NoNewPrivileges in system.conf then misses
    # the parked thread. Set the bit before exec so both inherit it.
    contents."/init".source = lib.mkForce (
      pkgs.writeShellScript "init" ''
        exec ${setpriv} --no-new-privs ${systemd} "$@"
      ''
    );
  };
}
