# GDM 51, the GNOME display manager, whose greeter is GNOME Shell 51 in its
# login mode. It follows the Nixpkgs 26.11 recipe, which the NixOS GDM
# module is written against, built for Wayland only.
#
# GDM needs no Fil-C source changes. Its patch (./patches/gdm-51.2.patch)
# carries forward the one part of Pizlix's GDM 46 patch that still applies:
# the greeter never blanks the screen or suspends. The GNOME 46 set's other
# hunks are gone: the greeter session can require the settings daemon again,
# since this set builds it, and GDM 51 no longer has the X11-only
# gdm-screenshot tool.
#
# There is no X server, Plymouth, SELinux or audit library here. GDM treats
# a failed spawn of a missing program as "not running", so Nixpkgs' path
# patch points the X server and Plymouth at the system profile, where
# neither exists.
final: prev: {
  gdm =
    (prev.gdm.override {
      xorg-server = "/run/current-system/sw";
      plymouth = "/run/current-system/sw";
      libx11 = null;
      libxau = null;
      audit = null;
      libselinux = null;
    }).overrideAttrs
      (old: {
        patches = old.patches ++ [ ./patches/gdm-51.2.patch ];
        buildInputs = builtins.filter (
          d: d != null && !builtins.isString d
        ) old.buildInputs;
        mesonFlags =
          builtins.filter (f: f != "-Dgdm-xsession=true") old.mesonFlags
          ++ [
            "-Dx11-support=false"
            "-Dplymouth=disabled"
            "-Dselinux=disabled"
            "-Dlibaudit=disabled"
          ];
      });

  gnome51-gdm-tests = import ./tests/gdm.nix {
    pkgs = final.pkgsBuildBuild;
    pkgsFilc = final;
  };
}
