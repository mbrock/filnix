# glycin 2.2, GNOME's image loading library, built with the Fil-C Rust
# compiler from ../rust.nix. glycin decodes each image in a separate loader
# process: libglycin-2 and libglycin-gtk4-2 are the C libraries that
# applications link, and glycin-loaders installs the loader programs. Here
# the loaders are image-rs, for PNG, JPEG, WebP and other raster formats, and
# svg, which renders through librsvg. The HEIF and JPEG XL loaders are left
# out: libjxl needs gperftools and libunwind, which have no Fil-C build, and
# nothing in the desktop needs HEIF yet.
#
# The Nixpkgs recipes build glycin with meson, which runs cargo. Here cargo
# runs through Pizlix's dispatch wrapper, as for librsvg: the library code is
# compiled by the Fil-C rustc, and build scripts and proc-macros by the
# native release. The build changes nine things.
#
# - The vendored glib-sys, gobject-sys and glib crates treat GType as a
#   pointer, as Fil-C's GLib does. Their patches are the librsvg ones,
#   carried from gtk-rs 0.19 to 0.22.
# - The OpenEXR decoder (the exr crate) computes its DCT without the pulp
#   crate, whose x86 code is partly module-level assembly that Fil-C
#   rejects.
# - The libc crate and rustix lay out struct epoll_event as Fil-C's glibc
#   declares it, unpacked, rather than as the x86_64 kernel does. Packed,
#   every key polling registers reads back as 0, and the D-Bus connection to
#   the loader waits forever.
# - rustix uses its libc backend. Its default Linux backend makes system
#   calls with inline assembly, which Fil-C does not accept. The libc
#   backend still makes a few through glibc's `syscall`, which in Fil-C
#   accepts only some system calls, so the patch makes eventfd and
#   memfd_create through their glibc functions.
# - concurrent-queue and event-listener fence with `atomic::fence` instead
#   of Intel-syntax inline assembly, which Fil-C turns into a trap.
# - glycin-core, the library's half of glycin, reads and drops the
#   sandbox's capabilities through glibc's capget and capset rather than
#   `syscall`, for the same reason as rustix. It also runs the loaders
#   without the bubblewrap sandbox unless an application asks for bwrap.
#   The Fil-C bubblewrap panics when it enters its namespaces through
#   `syscall(SYS_clone)`, and glycin's probe for a working bwrap only
#   recognizes a seccomp failure, so it would choose bwrap and fail.
# - Cargo ignores the crates' rust-version. glycin and gtk-rs 0.22 ask for
#   Rust 1.92 or 1.93, but they compile with the Fil-C rustc, which is 1.90.
# - Link-time optimisation is off. The Fil-C rustc does not support it.
# - The C libraries link through a wrapper that corrects the version script
#   the Fil-C rustc writes for them, which would otherwise hide their API.
#
# libglycin keeps its introspection data, because GNOME Shell decodes its
# wallpapers through the Gly typelib. libglycin-gtk4's is off, since nothing
# loads it through GObject introspection.
final: prev:
let
  rust = final.buildPackages.callPackage ../rust.nix {
    filcc = final.stdenv.cc;
    filc0 = final.stdenv.cc.components.filc0;
  };

  # The crates of glycin's Cargo.lock, fetched by the build platform's
  # cargo: the Fil-C package set's fetcher would first build a Fil-C cargo.
  vendor = final.buildPackages.libglycin.cargoDeps;

  # The linker for the C libraries, which are cdylibs. The Fil-C rustc writes
  # their version script with the pizlonated names of the exported
  # functions, but the staging Fil-C driver renames the names in a version
  # script itself. It finds nothing to rename, so `local: *` hides the whole
  # C API. This wrapper gives the driver the plain names back.
  linker = final.buildPackages.writeShellScriptBin "filcc" ''
    args=()
    for a in "$@"; do
      case "$a" in
        -Wl,--version-script=*)
          script=$(mktemp)
          sed -e 's/^\( *\)pizlonatedFI\*_\(.*;\)$/\1\2/' \
            -e '/pizlonated/d' "''${a#-Wl,--version-script=}" > "$script"
          args+=("-Wl,--version-script=$script")
          ;;
        *) args+=("$a") ;;
      esac
    done
    exec ${final.stdenv.cc}/bin/cc "''${args[@]}"
  '';

  portedCrates = [
    "glib-sys-0.22.8"
    "gobject-sys-0.22.6"
    "glib-0.22.8"
    "libc-0.2.189"
    "rustix-1.1.4"
    "concurrent-queue-2.5.0"
    "event-listener-5.4.2"
  ];

  glycinFilc =
    {
      # Crates patched in this package only.
      extraCrates ? [ ],
      # Whether the package is a C library, which cargo links as a cdylib.
      cLibrary ? false,
    }:
    old:
    {
      cargoDeps = null;

      # Nixpkgs's rustc and cargo, which target Fil-C here and have no
      # Fil-C build, and the hooks that set them up.
      nativeBuildInputs = builtins.filter (
        d:
        let
          n = d.pname or d.name or "";
        in
        !(
          final.lib.hasSuffix "rustc" n
          || final.lib.hasSuffix "cargo" n
          || builtins.elem n [
            "cargo-setup-hook.sh"
            "glycinPatchVendorHook"
          ]
        )
      ) old.nativeBuildInputs;

      depsBuildBuild = [ final.buildPackages.stdenv.cc ];

      # A writable copy of the vendored crates, with the ports applied and
      # glycin's sandbox pointed at the Fil-C bubblewrap, as Nixpkgs's
      # patchVendorHook does. The vendored crates list no file checksums,
      # so cargo accepts the patched files.
      postUnpack = ''
        cp -r ${vendor}/source-registry-0 $NIX_BUILD_TOP/cargo-vendor
        chmod -R u+w $NIX_BUILD_TOP/cargo-vendor
        ${final.lib.concatMapStrings (c: ''
          patch -d $NIX_BUILD_TOP/cargo-vendor/${c} -p1 < ${./patches + "/${c}.patch"}
        '') (portedCrates ++ extraCrates)}
        substituteInPlace $NIX_BUILD_TOP/cargo-vendor/glycin-core-4.0.3/src/sandbox.rs \
          --replace-fail '"--ro-bind",
                    "/usr",' '"--ro-bind-try", "/usr",' \
          --replace-fail '"bwrap"' '"${final.bubblewrap}/bin/bwrap"'
      '';

      # meson passes --target only in a cross build, and the dispatch wrapper
      # needs it; rust is dropped from the project languages because meson
      # would run the Fil-C rustc's output to check it.
      postPatch = ''
        patchShebangs build-aux
        substituteInPlace meson.build \
          --replace-fail "'rust',
          'c'," "'c'," \
          --replace-fail "if meson.is_cross_build()" "if true" \
          --replace-fail "meson.get_external_property('rust_target')" \
            "'x86_64-unknown-linux-gnu'" \
          --replace-fail "cargo_target_args = ['--target', cargo_build_target]" \
            "cargo_target_args = ['--target', cargo_build_target, '--ignore-rust-version']"
        mkdir -p .cargo
        cat > .cargo/config.toml <<EOF
        [source.crates-io]
        replace-with = "vendored-sources"
        [source.vendored-sources]
        directory = "$NIX_BUILD_TOP/cargo-vendor"
        EOF
      '';

      mesonFlags = old.mesonFlags ++ [ "-Dlto=false" ];

      env = (old.env or { }) // {
        CARGO = "${rust.cargo}/bin/cargo";
        RUSTC = "${rust.rustc}/bin/rustc";
        RUSTC_WRAPPER = "${rust.rustcDispatch}";
        CARGO_NET_OFFLINE = "true";
        CARGO_BUILD_TARGET = "x86_64-unknown-linux-gnu";
        CARGO_PROFILE_RELEASE_LTO = "false";
        RUSTFLAGS =
          "--cfg rustix_use_libc"
          + final.lib.optionalString cLibrary " -C linker=${linker}/bin/filcc";
      };

      preConfigure = (old.preConfigure or "") + ''
        export HOME=$TMPDIR
        export PATH=${rust.cargo}/bin:$PATH
      '';

    }
    // final.lib.optionalAttrs cLibrary {
      # Without introspection there is no API documentation to move.
      outputs = final.lib.remove "devdoc" old.outputs;
      postFixup = "";
    }
    // {
      passthru = (old.passthru or { }) // {
        inherit rust vendor;
      };

      # ../../lib/block-rust-go.nix marks the Nixpkgs recipes broken for
      # their rustc and cargo inputs, which this build replaces.
      meta = old.meta // {
        problems = removeAttrs (old.meta.problems or { }) [ "filc" ];
      };
    };
in
{
  libglycin = prev.libglycin.overrideAttrs (glycinFilc {
    extraCrates = [ "glycin-core-4.0.3" ];
    cLibrary = true;
  });

  libglycin-gtk4 =
    (prev.libglycin-gtk4.override { withIntrospection = false; }).overrideAttrs
      (glycinFilc {
        extraCrates = [ "glycin-core-4.0.3" ];
        cLibrary = true;
      });

  glycin-loaders =
    (prev.glycin-loaders.override {
      enabledLoaders = [
        "image-rs"
        "svg"
      ];
    }).overrideAttrs
      (
        old:
        glycinFilc { extraCrates = [ "exr-1.74.2" ]; } old
        // {
          buildInputs = builtins.filter (
            d:
            !(builtins.elem (d.pname or "") [
              "libheif"
              "libjxl"
            ])
          ) old.buildInputs;
        }
      );
}
