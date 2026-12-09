# GDM 46.2, the GNOME display manager, whose greeter is GNOME Shell in its
# login mode.
#
# The recipe and patches follow Nixpkgs 24.05, which the NixOS GDM module
# was written against. GDM needs no Fil-C source changes. Three hunks of
# Pizlix's patch apply here: the greeter session requires only the shell,
# because gnome-settings-daemon is not ported yet; the X11-only
# gdm-screenshot tool is not built, because GTK 3 here is Wayland-only; and
# the greeter never blanks the screen.
#
# GDM offers the Wayland session only when an Xwayland binary exists. This
# system has no Xwayland and mutter is built without it, so the probe is
# pointed at a stub that refuses to run. There is no X server or Plymouth.
{
  lib,
  stdenv,
  fetchurl,
  fetchpatch,
  replaceVars,
  writeShellScriptBin,
  buildPackages,
  pkgsBuildBuild,
  meson,
  ninja,
  pkg-config,
  itstool,
  gobject-introspection,
  glib,
  json-glib,
  accountsservice,
  libX11,
  libXau,
  libxcb,
  systemd,
  dconf,
  gtk3,
  libcanberra-gtk3,
  pam,
  libgudev,
  keyutils,
  coreutils,
  dbus,
  nixos-icons,
}:
let
  xwayland-absent = writeShellScriptBin "Xwayland" ''
    echo "Xwayland is not part of this Fil-C system" >&2
    exit 1
  '';
in
stdenv.mkDerivation (finalAttrs: {
  pname = "gdm";
  version = "46.2";

  outputs = [
    "out"
    "dev"
  ];

  src = fetchurl {
    url = "mirror://gnome/sources/gdm/46/gdm-${finalAttrs.version}.tar.xz";
    hash = "sha256-TuNFQioWU3FQzYQkUM2lKyyoaYS8Ue4gzcAl3PS9Jos=";
  };

  patches = [
    # GDM must find gnome-session on the session's PATH.
    # https://gitlab.gnome.org/GNOME/gdm/-/merge_requests/92
    (fetchpatch {
      url = "https://gitlab.gnome.org/GNOME/gdm/-/commit/ccecd9c975d04da80db4cd547b67a1a94fa83292.patch";
      hash = "sha256-5hKS9wjjhuSAYwXct5vS0dPbmPRIINJoLC0Zm1naz6Q=";
      revert = true;
    })
    (replaceVars ./patches/gdm-46-nixpkgs-fix-paths.patch {
      inherit coreutils dbus;
      xwayland = xwayland-absent;
      # Neither exists here; GDM treats a failed spawn as "not running".
      plymouth = "/run/current-system/sw";
      xorgserver = "/run/current-system/sw";
    })
    # The NixOS GDM module sets environment variables these patches read.
    ./patches/gdm-46-nixpkgs-gdm-x-session_extra_args.patch
    ./patches/gdm-46-nixpkgs-gdm-x-session_session-wrapper.patch
    ./patches/gdm-46-nixpkgs-gdm-session-worker_forward-vars.patch
    ./patches/gdm-46-nixpkgs-reset-environment.patch
    ./patches/gdm-46.2-nixos.patch
  ];

  mesonFlags = [
    "-Dinitial-vt=${finalAttrs.passthru.initialVT}"
    "-Dudev-dir=${placeholder "out"}/lib/udev/rules.d"
    "-Dsystemdsystemunitdir=${placeholder "out"}/lib/systemd/system"
    "-Dsystemduserunitdir=${placeholder "out"}/lib/systemd/user"
    "-Dplymouth=disabled"
    "-Dselinux=disabled"
    "-Dlibaudit=disabled"
    "-Dxdmcp=disabled"
    "--sysconfdir=/etc"
    "--localstatedir=/var"
  ];

  postPatch = ''
    echo '#!/bin/sh' > build-aux/find-x-server.sh
    echo 'echo /run/current-system/sw/bin/X' >> build-aux/find-x-server.sh
    patchShebangs --build build-aux/find-x-server.sh
  '';

  depsBuildBuild = [
    buildPackages.stdenv.cc
    pkgsBuildBuild.pkg-config
  ];

  nativeBuildInputs = [
    buildPackages.dconf
    buildPackages.glib
    itstool
    meson
    ninja
    pkg-config
    # libgdm's typelib, which the shell's login screen imports.
    gobject-introspection
  ];

  buildInputs = [
    accountsservice
    glib
    json-glib
    gtk3
    keyutils
    libX11
    libXau
    libxcb
    libcanberra-gtk3
    libgudev
    pam
    systemd
  ];

  preInstall = ''
    install -D ${
      replaceVars ./patches/gdm-46-nixpkgs-login-screen.gschema.override {
        icon = "${nixos-icons}/share/icons/hicolor/scalable/apps/nix-snowflake-white.svg";
      }
    } "$DESTDIR/$out/share/glib-2.0/schemas/org.gnome.login-screen.gschema.override"
  '';

  # GDM reads its configuration from /etc, so it is installed through
  # DESTDIR and moved, as in Nixpkgs.
  postInstall = ''
    for o in $(getAllOutputNames); do
      mv "$DESTDIR''${!o}" "$(dirname "''${!o}")"
    done
    mv "$DESTDIR/etc" "$out"
    rmdir --parents --ignore-fail-on-non-empty "$DESTDIR${builtins.storeDir}"
    ! test -e "$DESTDIR"
    glib-compile-schemas "$out/share/glib-2.0/schemas"
  '';

  env.DESTDIR = "dest";

  passthru = {
    # The NixOS GDM module reads these.
    initialVT = "7";
    dconfDb = "${finalAttrs.finalPackage}/share/gdm/greeter-dconf-defaults";
    dconfProfile = "user-db:user\nfile-db:${finalAttrs.passthru.dconfDb}";
  };

  meta = {
    description = "GNOME display manager";
    homepage = "https://gitlab.gnome.org/GNOME/gdm";
    license = lib.licenses.gpl2Plus;
    platforms = lib.platforms.linux;
  };
})
