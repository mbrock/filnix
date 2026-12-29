# FTLC links its own objects into static executables with its embedded libc.
# Use a separate target stage even on x86-64 so build tools still use GCC.
{ nixpkgs }:
import nixpkgs {
  localSystem = "x86_64-linux";
  crossOverlays = [
    (final: prev: {
      ftlc = final.stdenv.cc.cc;
      xxhash = prev.xxhash.overrideAttrs { cmakeFlags = [ "-DBUILD_SHARED_LIBS=OFF" ]; };
    })
  ];
  config.replaceCrossStdenv =
    { buildPackages, baseStdenv }:
    baseStdenv.override {
      cc =
        (buildPackages.wrapCCWith {
          cc = buildPackages.callPackage ../packages/ftlc.nix { } // {
            hardeningUnsupportedFlags = [
              "strictflexarrays1"
              "pic"
              "fortify"
              "zerocallusedregs"
            ];
          };
          bintools = buildPackages.bintoolsNoLibc;
          useCcForLibs = false;
          # FTLC defaults to Haswell, which is newer than the Nix target.
          nixSupport.cc-cflags-before = "-march=x86-64";
          extraBuildCommands = ''
            # The wrapper adds -B and -L for a compiler lib directory that FTLC lacks.
            : > "$out/nix-support/cc-cflags"
            : > "$out/nix-support/cc-ldflags"
            wrap ftlc "$wrapper" "$ccPath/ftlc"
            ln -s ftlc "$out/bin/ftlc++"
            ln -s ftlc "$out/bin/cc"
            ln -s ftlc "$out/bin/c++"
            cat > "$out/nix-support/cc-wrapper-hook" <<'EOF'
            export FTLC_JOBS="''${NIX_BUILD_CORES:-1}"
            # Nixpkgs adds this GCC-only option in reproducible-builds.sh.
            for i in "''${!extraAfter[@]}"; do
              if [[ ''${extraAfter[i]} == -frandom-seed=* ]]; then unset 'extraAfter[i]'; fi
            done
            EOF
          '';
        }).overrideAttrs
          {
            # A build-time GCC can precede cc on PATH. Give CC and CXX unique names.
            preFixup = ''
              export named_cc=ftlc named_cxx=ftlc++
            '';
          };
    };
}
