# GLib, gobject-introspection, Pango and GTK at the versions Nixpkgs 26.11
# ships for GNOME 51. The release ports (ports.nix) pin GLib 2.80.4 and GI
# 1.80.1 for every Fil-C set, so `prev.glib` here is already that port. This
# overlay builds the new versions from Nixpkgs' own recipes instead, with
# the release ports' Fil-C patches forward-ported into ./patches.
#
# GLib's and GI's code generators are target-dependent: GType is a pointer
# under Fil-C, so the C they emit differs. ports/build-tools.nix therefore
# gives Fil-C builds native "twins" of GLib and GI, at the release ports'
# versions, through this set's view of pkgsBuildHost. This overlay replaces
# those twins with 2.90.1 and 1.86.0, the versions Nixpkgs builds natively,
# so the generated code only uses APIs the target GLib has.
final: prev:
let
  inherit (final) lib;
  nixpkgs = prev.path;
  # pkgsBuildHost, the build platform's packages for Fil-C builds, is
  # already the view with the release twins; its callPackage still sees the
  # ordinary packages.
  bh = prev.pkgsBuildHost;

  # Select hunks of a port patch by file, keeping one source for them.
  hunks =
    name: portPatch: files:
    bh.runCommand name { nativeBuildInputs = [ bh.patchutils ]; } ''
      filterdiff ${lib.concatMapStringsSep " " (f: "-i '*/${f}'") files} \
        ${portPatch} > $out
      test -s $out
    '';

  # Move a release port to another version, replacing its port patches.
  repin =
    pkg:
    {
      version,
      hash,
      url,
      patches,
    }:
    pkg.overrideAttrs (
      finalAttrs: old: {
        inherit version patches;
        # The release pin sets name; derive it again so renames such as
        # gtk4-demos show.
        name = "${finalAttrs.pname}-${version}";
        src = final.fetchurl {
          url = url version;
          inherit hash;
        };
      }
    );

  # gio-querymodules loads the modules it indexes, so consumers must run
  # the Fil-C one rather than the build GLib's. Meson prefers a cross file's
  # binaries over its native pkg-config lookup.
  gioQuerymodulesCrossFile = ''
    mkdir -p "$dev/share/meson"
    cat > "$dev/share/meson/gio-querymodules.ini" <<EOF
    [binaries]
    gio-querymodules = '$dev/bin/gio-querymodules'
    EOF
    cat >> "$dev/nix-support/setup-hook" <<EOF

    if (( hostOffset == 0 )) && [[ -z "\''${filcGioQuerymodulesCrossFile-}" ]]; then
      filcGioQuerymodulesCrossFile=1
      mesonFlagsArray+=("--cross-file=$dev/share/meson/gio-querymodules.ini")
    fi
    EOF
  '';

  # The native twins (see ports/build-tools.nix for why they exist and why
  # only this set's view of pkgsBuildHost names them).
  twins = rec {
    glib =
      (bh.callPackage (nixpkgs + "/pkgs/by-name/gl/glib/package.nix") {
        # The target GLib generates its own GIRs.
        withIntrospection = false;
      }).overrideAttrs
        (old: {
          patches = old.patches ++ [
            (hunks "glib-filc-generators.patch" ./patches/glib-2.90.1.patch [
              "gio/gdbus-2.0/codegen/codegen.py"
              "gobject/glib-genmarshal.in"
            ])
          ];
          doCheck = false;
          mesonFlags = map (
            f: if f == "-Dtests=true" then "-Dtests=false" else f
          ) old.mesonFlags;
          # Native build tools such as gdk-pixbuf propagate the ordinary
          # GLib, whose unpatched generators can precede these on PATH and in
          # the build pkg-config path, where Meson looks them up
          # (gio-2.0's gdbus_codegen). Put these first once all hooks have
          # run.
          postFixup = (old.postFixup or "") + ''
            mkdir -p $dev/libexec/filc-generators
            for tool in gdbus-codegen glib-genmarshal glib-mkenums; do
              ln -s $dev/bin/$tool $dev/libexec/filc-generators/$tool
            done
            cat >> $dev/nix-support/setup-hook <<EOF

            _filcGlibGenerators() {
              PATH="$dev/libexec/filc-generators:\$PATH"
              export PKG_CONFIG_PATH_FOR_BUILD="$dev/lib/pkgconfig\''${PKG_CONFIG_PATH_FOR_BUILD:+:\$PKG_CONFIG_PATH_FOR_BUILD}"
            }
            postHooks+=(_filcGlibGenerators)
            EOF
          '';
        });

    gobject-introspection-unwrapped =
      (bh.callPackage
        (nixpkgs + "/pkgs/development/libraries/gobject-introspection")
        {
          inherit glib;
          # Only its library path reaches the scanner.
          cairo = bh.cairo.override { inherit glib; };
        }
      ).overrideAttrs
        (old: {
          patches = old.patches ++ [
            (hunks "gobject-introspection-filc-scanner.patch"
              ./patches/gobject-introspection-1.86.0.patch
              [
                "girepository/gdump.c"
                "girepository/gitypelib-internal.h"
                "giscanner/ccompiler.py"
                "giscanner/dumper.py"
                "meson.build"
                "tests/scanner/test_ccompiler.py"
                "tools/meson.build"
              ]
            )
          ];
          postPatch = (old.postPatch or "") + ''
            # Fil-C GLib's gtype.h provides uintptr_t; native GLib's does not.
            sed -i '/#include <stdio.h>/a #include <stdint.h>' girepository/gdump.c
            # Fil-C builds have no ldd on PATH; the scanner runs it on dumpers.
            substituteInPlace giscanner/shlibs.py \
              --replace-fail "['ldd', binary.args[0]]" "['${lib.getBin bh.stdenv.cc.libc}/bin/ldd', binary.args[0]]"
          '';
          # Resolve GIR includes against the Fil-C libraries being linked
          # rather than build-platform GIRs, which XDG_DATA_DIRS lists first.
          # The scanner searches GI_GIR_PATH before XDG_DATA_DIRS.
          postFixup = (old.postFixup or "") + ''
            cat >> "$dev/nix-support/setup-hook" <<'EOF'

            _filcTargetGirPath() {
              if [ -d "$1/share/gir-1.0" ]; then
                addToSearchPath GI_GIR_PATH "$1/share/gir-1.0"
              fi
            }
            addEnvHooks "$targetOffset" _filcTargetGirPath
            EOF
            # Native PyGObject propagates the ordinary GI, whose scanner
            # can precede this one on PATH; see the GLib twin.
            cat >> "$dev/nix-support/setup-hook" <<EOF
            _filcGirTools() {
              PATH="$dev/bin:\$PATH"
              export PKG_CONFIG_PATH_FOR_BUILD="$dev/lib/pkgconfig\''${PKG_CONFIG_PATH_FOR_BUILD:+:\$PKG_CONFIG_PATH_FOR_BUILD}"
            }
            postHooks+=(_filcGirTools)
            EOF
          '';
        });

    gobject-introspection = bh.callPackage (
      nixpkgs + "/pkgs/development/libraries/gobject-introspection/wrapper.nix"
    ) { inherit gobject-introspection-unwrapped; };
  };
in
{
  pkgsBuildHost = prev.pkgsBuildHost // twins;

  # Sandbox checks of this overlay's packages (./tests/base.nix).
  gnome51-base-tests = import ./tests/base.nix {
    pkgs = final.pkgsBuildBuild;
    pkgsFilc = final;
  };

  glib =
    (final.callPackage (nixpkgs + "/pkgs/by-name/gl/glib/package.nix") {
      libsysprof-capture = null;
      # GLib 2.80 and later generate their own GIRs, including the GioUnix
      # and GLibUnix namespaces GNOME Shell loads. The scanner is the
      # build-tool twin above; it compiles and runs a Fil-C dumper.
      withIntrospection = true;
    }).overrideAttrs
      (old: {
        patches = old.patches ++ [ ./patches/glib-2.90.1.patch ];
        mesonFlags =
          map (
            f:
            {
              "-Dtests=true" = "-Dtests=false";
              "-Dsysprof=enabled" = "-Dsysprof=disabled";
            }
            .${f} or f
          ) old.mesonFlags
          ++ [
            (lib.mesonBool "dtrace" false)
            (lib.mesonBool "systemtap" false)
          ];
        doCheck = false;
        postFixup = (old.postFixup or "") + gioQuerymodulesCrossFile;
      });

  gobject-introspection-unwrapped =
    (final.callPackage
      (nixpkgs + "/pkgs/development/libraries/gobject-introspection")
      {
        # Fil-C executables run on the build machine, so the scanner and
        # compiler built here generate this package's own GIRs.
        gobject-introspection-unwrapped = null;
      }
    ).overrideAttrs
      (old: {
        patches = old.patches ++ [ ./patches/gobject-introspection-1.86.0.patch ];
        nativeBuildInputs = builtins.filter (
          input: input != null
        ) old.nativeBuildInputs;
        # _giscanner is compiled with Fil-C and must be loaded by Fil-C Python.
        mesonFlags =
          builtins.filter (f: f != "-Dgi_cross_use_prebuilt_gi=true") old.mesonFlags
          ++ [
            "-Dgi_cross_use_prebuilt_gi=false"
            "-Dpython=${
              final.python3.withPackages (ps: [
                ps.mako
                ps.markdown
                ps.setuptools
              ])
            }/bin/python3"
          ];
        outputs = builtins.filter (output: output != "devdoc") old.outputs;
        # The installed scanner also needs ldd when inspecting downstream
        # dumpers. Meson 1.12 keys override_find_program() by machine, so a
        # native lookup no longer finds the in-tree scanner, which is a host
        # program that runs here.
        postPatch = (old.postPatch or "") + ''
          substituteInPlace giscanner/shlibs.py \
            --replace-fail "['ldd', binary.args[0]]" "['${final.buildPackages.glibc.bin}/bin/ldd', binary.args[0]]"
          substituteInPlace gir/meson.build tests/meson.build \
            --replace-fail "find_program('g-ir-scanner', native: true" "find_program('g-ir-scanner'"
        '';
        # Nixpkgs copies the build GI's documentation and tests when cross
        # compiling; this build has its own.
        postInstall = "";
      });

  # PyGObject 3.48's test libraries compile GI's test sources with
  # _GI_EXTERN, but GI 1.86's test headers use _GI_TEST_EXTERN. Nothing
  # installed uses those libraries, so the GNOME 51 set skips them.
  pythonPackagesExtensions = prev.pythonPackagesExtensions ++ [
    (pyfinal: pyprev: {
      pygobject3 = pyprev.pygobject3.overrideAttrs (old: {
        mesonFlags = (old.mesonFlags or [ ]) ++ [ "-Dtests=false" ];
        doCheck = false;
        doInstallCheck = false;
      });
    })
  ];

  # Graphene points its installed introspection test at a Python with
  # PyGObject. The release port of PyGObject, 3.48, does not build against
  # GI 1.86's test headers, and 26.11's 3.58 is not ported yet, so leave
  # that test's interpreter unresolved. The build-time tests still run.
  graphene = prev.graphene.overrideAttrs {
    postPatch = ''
      patchShebangs tests/gen-installed-test.py
    '';
  };

  # The release ports pin Pango and GTK 4 back and patch them; keep their
  # build settings and move them to 26.11's versions with forward-ported
  # patches. GTK 3 is already at 26.11's 3.24.52 there.
  pango = repin prev.pango {
    version = "1.58.2";
    hash = "sha256-NCOFtso7fHNFXXyAoTt9vkSJ4AvDvUxb1u1NzkIeN0o=";
    url = v: "mirror://gnome/sources/pango/1.58/pango-${v}.tar.xz";
    patches = [ ./patches/pango-1.58.2.patch ];
  };

  gtk4 = repin prev.gtk4 {
    version = "4.24.1";
    hash = "sha256-6Yq+cg4WEpyMD1B2He4KLpriR4BV4xAY9s+Xf89lE+k=";
    url = v: "mirror://gnome/sources/gtk/4.24/gtk-${v}.tar.xz";
    patches = [ ./patches/gtk-4.24.1.patch ];
  };
}
