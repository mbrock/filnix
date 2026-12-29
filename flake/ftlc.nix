# FTLC links its own objects into static executables with its embedded libc.
# Use a separate target stage even on x86-64 so build tools still use GCC.
{ nixpkgs }:
import nixpkgs {
  localSystem = "x86_64-linux";
  crossSystem = {
    system = "x86_64-linux";
    isStatic = true;
  };
  crossOverlays = [
    (final: prev: { ftlc = final.stdenv.cc.cc; })
    (import ../ftlc-ports)
  ];
  config.replaceCrossStdenv =
    { buildPackages, baseStdenv }:
    let
      # FTLC replays each translation unit at link time, after Nix has
      # removed the library's build tree. Keep private headers in the object.
      compiler =
        (buildPackages.callPackage ../packages/ftlc.nix { }).overrideAttrs
          {
            patches = [ ../packages/ftlc-archive-headers.patch ];
            postCheck = ''
              mkdir private
              echo '#define ANSWER 37' > private/value.h
              printf '#include "value.h"\nint answer(void) { return ANSWER; }\n' > private/value.c
              build/ftlc -c private/value.c -o value.o
              ar rcs libanswer.a value.o
              rm -r private value.o
              echo 'int answer(void); int main(void) { return answer() != 37; }' > consumer.c
              build/ftlc consumer.c -L. -lanswer -o consumer
              ./consumer
            '';
          };
      # Some configure scripts accept --enable-shared but ignore the
      # --disable-shared that Nixpkgs appends for static targets.
      staticStdenv = buildPackages.stdenvAdapters.overrideMkDerivationArgs (args: {
        configureFlags = builtins.filter (
          flag: flag != "--enable-shared" && flag != "--disable-static"
        ) (args.configureFlags or [ ]);
      }) baseStdenv;
    in
    staticStdenv.override {
      cc = buildPackages.wrapCCWith {
        # lib.getExe stdenv.cc must find the unprefixed driver as well.
        name = "ftlc";
        cc = compiler // {
          hardeningUnsupportedFlags = [
            "strictflexarrays1"
            "pic"
            "fortify"
            "shadowstack"
            "stackclashprotection"
            "trivialautovarinit"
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
          ln -s ftlc "$out/bin/$named_cc"
          ln -s ftlc "$out/bin/$named_cxx"
          ln -s ftlc "$out/bin/cc"
          ln -s ftlc "$out/bin/c++"
          cat > "$out/nix-support/cc-wrapper-hook" <<'EOF'
          export FTLC_JOBS="''${NIX_BUILD_CORES:-1}"
          # Nixpkgs adds this GCC-only option in reproducible-builds.sh.
          for i in "''${!extraAfter[@]}"; do
            if [[ ''${extraAfter[i]} == -frandom-seed=* ]]; then unset 'extraAfter[i]'; fi
          done
          # cc-wrapper tests index zero before passing the whole array.
          extraAfter=("''${extraAfter[@]}")
          EOF
        '';
      };
    };
}
