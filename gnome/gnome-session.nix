# gnome-session 46.0, the session manager that starts GNOME Shell and the
# settings daemons and tracks the session's phases.
#
# The recipe follows Nixpkgs 24.05's. Pizlix's patch drops the two X11-only
# helpers, since this set's GTK 3 is Wayland-only, and lets libelogind stand
# in for libsystemd, which changes nothing here because NixOS has systemd.
# gnome-session-ctl, which the systemd user units call, comes from the
# separate nix-community package as in Nixpkgs.
#
# gnome-settings-daemon is not ported yet, so the GNOME session requires
# only the shell (see postPatch).
{
  lib,
  stdenv,
  fetchurl,
  fetchFromGitHub,
  replaceVars,
  buildPackages,
  pkgsBuildBuild,
  meson,
  ninja,
  pkg-config,
  gettext,
  makeWrapper,
  glib,
  gtk3,
  libICE,
  libSM,
  gnome-desktop,
  json-glib,
  xtrans,
  gsettings-desktop-schemas,
  gnome-settings-daemon-schemas,
  systemd,
  libepoxy,
  dbus,
  bash,
}:
let
  gnome-session-ctl = stdenv.mkDerivation {
    pname = "gnome-session-ctl";
    version = "42.0";
    src = fetchFromGitHub {
      owner = "nix-community";
      repo = "gnome-session-ctl";
      rev = "42.0";
      hash = "sha256-XGJVmlxqbJ/1frbzn2TI7BJm449xeLk43xMMqFsLYko=";
    };
    depsBuildBuild = [ pkgsBuildBuild.pkg-config ];
    nativeBuildInputs = [
      meson
      ninja
      pkg-config
    ];
    buildInputs = [
      glib
      systemd
    ];
  };
in
stdenv.mkDerivation (finalAttrs: {
  pname = "gnome-session";
  version = "46.0";

  outputs = [
    "out"
    "sessions"
  ];

  src = fetchurl {
    url = "mirror://gnome/sources/gnome-session/46/gnome-session-${finalAttrs.version}.tar.xz";
    hash = "sha256-xuFiSvYJC8ThoZH+Imir+nqN4HgxynpX8hfmeb97mlQ=";
  };

  patches = [
    ./patches/gnome-session-46.0.patch
    (replaceVars ./patches/gnome-session-46-nixpkgs-fix-paths.patch {
      gsettings = "${glib.bin}/bin/gsettings";
      dbusLaunch = "${dbus.lib}/bin/dbus-launch";
      bash = "${bash}/bin/bash";
    })
  ];

  depsBuildBuild = [
    buildPackages.stdenv.cc
    pkgsBuildBuild.pkg-config
  ];

  nativeBuildInputs = [
    meson
    ninja
    pkg-config
    gettext
    makeWrapper
    buildPackages.glib
    buildPackages.python3
  ];

  buildInputs = [
    glib
    gtk3
    libICE
    libSM
    gnome-desktop
    json-glib
    xtrans
    gsettings-desktop-schemas
    systemd
    libepoxy
  ];

  mesonFlags = [
    "-Ddocbook=false"
    "-Dman=false"
  ];

  postPatch = ''
    # The GNOME session requires sixteen gnome-settings-daemon components,
    # and gnome-session gives up on a session whose required component is
    # missing. Until the daemon is ported the session requires only the
    # shell, as Pizlix's session does.
    sed -i '/^required_components = {/,/^}/c required_components = { desktop_plain: [] }' \
      data/meson.build

    chmod +x meson_post_install.py
    patchShebangs --build meson_post_install.py

    find data/ -type f -name "*.service.in" -exec sed -i \
      -e "s,@libexecdir@/gnome-session-ctl,${gnome-session-ctl}/libexec/gnome-session-ctl,g" \
      {} +
  '';

  # GDM must not offer the GNOME sessions unless GNOME is installed, so they
  # live in their own output, as in Nixpkgs.
  postInstall = ''
    mkdir $sessions
    moveToOutput share/wayland-sessions "$sessions"
    moveToOutput share/xsessions "$sessions"
    rm -rf $out/libexec/gnome-session-ctl
  '';

  # bin/gnome-session resets the environment under Wayland, so the binary
  # it execs is the one wrapped.
  preFixup = ''
    wrapProgram "$out/libexec/gnome-session-binary" \
      --suffix XDG_DATA_DIRS : "$out/share:$out/share/gsettings-schemas/$name:${gsettings-desktop-schemas}/share/gsettings-schemas/${gsettings-desktop-schemas.name}" \
      --suffix XDG_DATA_DIRS : "${gnome-settings-daemon-schemas}/share/gsettings-schemas/${gnome-settings-daemon-schemas.name}"
  '';

  passthru = {
    inherit gnome-session-ctl;
    providedSessions = [ "gnome" ];
  };

  meta = {
    description = "GNOME session manager";
    homepage = "https://gitlab.gnome.org/GNOME/gnome-session";
    license = lib.licenses.gpl2Plus;
    platforms = lib.platforms.linux;
  };
})
