# The GNOME 46 desktop on the staging toolchain, after Filip's Pizlix.
#
# This overlay pins the desktop to Pizlix's GNOME 46 versions and applies
# Pizlix's patches, which are extracted from upstream deluge into ./patches.
# It is applied after ./common.nix, which holds the fixes to Nixpkgs 26.11
# packages that any Fil-C GNOME needs, and only to
# legacyPackages.pkgsFilcGnome; the release package set and its ports are
# unaffected. GNOME 51, which Nixpkgs 26.11 ships, is the set in ./51.
final: prev: {
  mesa = final.callPackage ./mesa.nix { };

  # mutter and the shell 46 read GNOME 46's settings keys.
  gsettings-desktop-schemas = prev.gsettings-desktop-schemas.overrideAttrs {
    version = "46.1";
    src = final.fetchurl {
      url = "mirror://gnome/sources/gsettings-desktop-schemas/46/gsettings-desktop-schemas-46.1.tar.xz";
      hash = "sha256-m4gQFDemlY6+a72BLkm78dCcxmcBHkFVWdhH6HBGimE=";
    };
  };

  mutter = final.callPackage ./mutter.nix { };

  gnome-shell = final.callPackage ./gnome-shell.nix { };

  gnome-session = final.callPackage ./gnome-session.nix { };

  gdm = final.callPackage ./gdm.nix { };

  # GNOME Shell needs libgnome-desktop-4 and gcr 4; Pizlix's patches add
  # their symbol maps' pizlonated names.
  gnome-desktop = prev.gnome-desktop.overrideAttrs (old: {
    version = "44.5";
    src = final.fetchurl {
      url = "mirror://gnome/sources/gnome-desktop/44/gnome-desktop-44.5.tar.xz";
      hash = "sha256-IOCZWm46A+jBAmxaJ7w/Reaf/MOSrXQ9yrYQelQdIy8=";
    };
    patches = (old.patches or [ ]) ++ [ ./patches/gnome-desktop-44.5.patch ];
  });

  gcr_4 = prev.gcr_4.overrideAttrs (old: {
    version = "4.3.0";
    src = final.fetchurl {
      url = "mirror://gnome/sources/gcr/4.3/gcr-4.3.0.tar.xz";
      hash = "sha256-w+6HKOQ2SwOX9DX6IPkvkBqxOdKyZPTgWdZ7PA9DzTY=";
    };
    patches = (old.patches or [ ]) ++ [ ./patches/gcr-4.3.0.patch ];
  });

  # gjs 1.80 imports the GioUnix and GLibUnix namespaces, whose typelibs
  # GLib 2.80 builds itself. Filnix's GLib is built without introspection,
  # so ./gir holds the two GIR files from Nixpkgs 24.05's native GLib 2.80.2,
  # with their library paths replaced, compiled here against this set's GLib.
  glib-unix-typelibs =
    final.runCommand "glib-unix-typelibs-2.80"
      {
        nativeBuildInputs = [ final.buildPackages.gobject-introspection ];
      }
      ''
        mkdir -p $out/lib/girepository-1.0 $out/share/gir-1.0
        for gir in ${./gir}/*.gir; do
          name=$(basename $gir .gir)
          sed 's|@glib@|${final.glib.out}|g' $gir > $out/share/gir-1.0/$name.gir
          g-ir-compiler --includedir=${final.gobject-introspection.dev}/share/gir-1.0 \
            --includedir=$out/share/gir-1.0 \
            $out/share/gir-1.0/$name.gir -o $out/lib/girepository-1.0/$name.typelib
        done
      '';

  # GNOME Shell reads gnome-settings-daemon's settings (touchscreen, power,
  # media keys) and refuses to build its panel without them. The daemon
  # itself pulls in colord, libwacom and CUPS, so until it is ported this
  # installs only its schemas, generated as its data/meson.build does.
  gnome-settings-daemon-schemas =
    let
      version = "46.0";
      name = "gnome-settings-daemon-schemas-${version}";
    in
    final.runCommand name
      {
        src = final.fetchurl {
          url = "mirror://gnome/sources/gnome-settings-daemon/46/gnome-settings-daemon-${version}.tar.xz";
          hash = "sha256-C5oPZPoYqOfgm0yVo/dU+gM8LNvS3DVwHwYYVywcs9c=";
        };
        nativeBuildInputs = [ final.buildPackages.glib.dev ];
      }
      ''
        tar xf $src --strip-components=2 gnome-settings-daemon-${version}/data
        dir=$out/share/gsettings-schemas/${name}/glib-2.0/schemas
        mkdir -p $dir
        for f in *.gschema.xml.in; do
          [ $f = org.gnome.settings-daemon.plugins.wwan.gschema.xml.in ] && continue
          sed 's/@GETTEXT_PACKAGE@/gnome-settings-daemon/g' $f > $dir/''${f%.in}
        done
        glib-mkenums --comments '<!-- @comment@ -->' --fhead '<schemalist>' \
          --vhead '  <@type@ id="org.gnome.settings-daemon.@EnumName@">' \
          --vprod '    <value nick="@valuenick@" value="@valuenum@"/>' \
          --vtail '  </@type@>' --ftail '</schemalist>' gsd-enums.h \
          > $dir/org.gnome.settings-daemon.enums.xml
        glib-compile-schemas --strict $dir
      '';

  spidermonkey_115 = final.callPackage ./mozjs.nix { };

  gjs = final.callPackage ./gjs.nix { };

  # WebKitGTK with the GTK 4 API, for Epiphany. It shapes text with
  # HarfBuzz's ICU backend; Nixpkgs' harfbuzzFull would also pull in its
  # Python test tools as Fil-C packages.
  webkitgtk_6_0 = final.callPackage ./webkitgtk.nix {
    harfbuzz = final.harfbuzz.override { withIcu = true; };
  };

  libadwaita = final.callPackage ./libadwaita.nix { };

  epiphany = final.callPackage ./epiphany.nix { };
}
