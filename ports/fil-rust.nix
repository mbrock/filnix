# Fil-Rust uses the native Rust triple for both sides of a cross build.
# The native Cargo hooks pass that triple explicitly. The dispatcher sends
# those units to Fil-Rust and keeps build scripts and proc macros native.
{ pkgs, filcc-staging }:
final: prev:
let
  inherit (pkgs) lib;
  rust = pkgs.callPackage ../gnome/rust.nix {
    filcc = filcc-staging;
    filc0 = filcc-staging.components.filc0;
  };
  target = pkgs.stdenv.hostPlatform.rust.rustcTarget;
  # Use Cargo's native target name but link to this system's Fil-C sysroot.
  # The dispatcher overrides the linker for host units.
  hooks = pkgs.callPackages (pkgs.path + "/pkgs/build-support/rust/hooks") {
    stdenv = pkgs.stdenv // {
      inherit (final.stdenv) cc;
    };
    # Otherwise the build and check hooks overwrite the configured linker
    # and CC with native GCC immediately before invoking Cargo.
    rust.envVars.setEnv = "";
  };
  env = {
    RUSTC = "${rust.rustc}/bin/rustc";
    RUSTC_WRAPPER = "${rust.rustcDispatch}";
    CARGO_BUILD_TARGET = target;
    CARGO_PROFILE_RELEASE_LTO = "off";
  };
  withRust = old: { env = (old.env or { }) // env; };
  platform = pkgs.rustPlatform // {
    inherit (rust) cargo rustc;
    inherit (hooks) cargoBuildHook cargoCheckHook cargoSetupHook;
    buildRustPackage = lib.extendMkDerivation {
      constructDrv = pkgs.rustPlatform.buildRustPackage.override {
        inherit (hooks) cargoBuildHook cargoCheckHook cargoSetupHook;
        inherit (final) stdenv;
        cargo = rust.cargo;
        rustc = rust.rustc // {
          targetPlatforms = [ "x86_64-linux" ];
          badTargetPlatforms = [ ];
        };
      };
      # cargo-auditable installs its own RUSTC_WRAPPER.
      extendDrvArgs = _: old: withRust old // { auditable = false; };
    };
  };
  args = {
    rustPlatform = platform;
  };
in
{
  filRustPlatform = platform;
  nixos-init = prev.nixos-init.override args;
  makeInitrdNGTool = prev.makeInitrdNGTool.override args;
  switch-to-configuration-ng =
    (prev.switch-to-configuration-ng.override args).overrideAttrs
      {
        # Nixpkgs' Clippy driver requires its own rustc. Keep the Cargo tests.
        nativeCheckInputs = [ ];
        preCheck = "";
      };
  fish = prev.fish.override (
    args
    // {
      inherit (rust) cargo rustc;
      stdenv = final.stdenv // {
        mkDerivation = lib.extendMkDerivation {
          constructDrv = final.stdenv.mkDerivation;
          extendDrvArgs =
            _: old:
            withRust old
            // {
              # serial_test's contended scc wait queue stores pointers in
              # AtomicUsize. Serialize the suite in the test harness instead.
              RUST_TEST_THREADS = "1";
              # Generating a static pointer pair per translation exhausts
              # memory in Fil-Rust. Load the embedded catalogs on demand.
              patches = old.patches ++ [
                ../patches/fish-gettext-maps.patch
                ../patches/fish-process.patch
              ];
              cmakeFlags = old.cmakeFlags ++ [
                (lib.cmakeFeature "Rust_CARGO_TARGET" target)
              ];
            };
        };
      };
    }
  );
}
