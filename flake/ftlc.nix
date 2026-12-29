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
            patches = [
              ../packages/ftlc-archive-headers.patch
              ../packages/ftlc-prefetch.patch
              ../packages/ftlc-callbacks.patch
              ../packages/ftlc-word-slices.patch
              ../packages/ftlc-defer-dispatch.patch
            ];
            postCheck = ''
              # A fresh thread has no spare space for the prefetcher's first allocation.
              cat > prefetch.cpp <<'EOF'
              #include "support/support.cpp"
              int main() {
                  std::thread([] {
                      Ftl::enable_arena_chunk_prefault();
                      Ftl::release_arena_chunk(Ftl::new_arena_chunk(), Ftl::arena_chunk_size);
                  }).join();
              }
              EOF
              $CXX -std=c++23 -O0 -Isrc -pthread -ffunction-sections -fdata-sections \
                -Wl,--gc-sections prefetch.cpp -o prefetch
              timeout 10 ./prefetch

              mkdir private
              echo '#define ANSWER 37' > private/value.h
              printf '#include "value.h"\nint answer(void) { return ANSWER; }\n' > private/value.c
              build/ftlc -c private/value.c -o value.o
              ar rcs libanswer.a value.o
              rm -r private value.o
              echo 'int answer(void); int main(void) { return answer() != 37; }' > consumer.c
              build/ftlc consumer.c -L. -lanswer -o consumer
              ./consumer

              # Only the initializer references the archive member. Its
              # constructor must run even if nobody calls the callback.
              cat > callback.c <<'EOF'
              extern int ran;
              __attribute__((constructor)) static void init(void) { ran = 37; }
              int callback(int x) { return x; }
              EOF
              cat > table.c <<'EOF'
              extern int callback(int);
              int (*p)(int) = callback;
              int ran;
              int main(void) { return ran != 37; }
              EOF
              build/ftlc -c callback.c -o callback.o
              ar rcs libcallback.a callback.o
              build/ftlc -c table.c -o table.o
              build/ftlc table.o -L. -lcallback -o table
              ./table

              # An early unit calls through a pointer supplied by a later unit.
              echo 'int apply(int (*f)(int)) { return f(7); }' > apply.c
              cat > later.c <<'EOF'
              int apply(int (*)(int));
              static int triple(int x) { return 3 * x; }
              int main(void) { return apply(triple) != 21; }
              EOF
              build/ftlc apply.c later.c -o dispatch
              ./dispatch

              # Extracting bytes from a word must preserve each byte's signedness.
              cat > word.c <<'EOF'
              int main(int argc, char **argv) {
                  union {
                      unsigned short word;
                      struct { unsigned char lo; signed char hi; } bytes;
                  } u = { .word = 0x81f0 + argc };
                  return u.bytes.lo != 241 || u.bytes.hi != -127;
              }
              EOF
              build/ftlc -O2 word.c -o word
              ./word
            '';
          };
      # Some configure scripts accept --enable-shared but ignore the
      # --disable-shared that Nixpkgs appends for static targets.
      staticStdenv = buildPackages.stdenvAdapters.overrideMkDerivationArgs (args: {
        configureFlags = builtins.filter (
          flag: flag != "--enable-shared" && flag != "--disable-static"
        ) (args.configureFlags or [ ]);
      }) baseStdenv;
      compact = "${buildPackages.python3}/bin/python3 ${../packages/ftlc-compact.py}";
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

          # Only the installed archive has a stable member order.
          cat >> "$out/nix-support/setup-hook" <<'EOF'
          compactFtlcArchives() {
            # Some outputs, such as Bash's dev directory, do not exist yet.
            [[ -d "$prefix" ]] || return 0
            find "$prefix" -type f -name '*.a' -exec ${compact} {} +
          }
          fixupOutputHooks+=(compactFtlcArchives)
          EOF

          # The first member supplies the header even if only the second is used.
          mkdir producer
          (
            cd producer
            echo '#define VALUE 37' > shared.h
            for name in first second; do
              printf '#include "shared.h"\nint %s(void) { return VALUE; }\n' "$name" > "$name.c"
              "$ccPath/ftlc" -c "$name.c" -o "$name.o"
            done
            ${buildPackages.buildPackages.binutils}/bin/ar rcs ../libpair.a first.o second.o
          )
          rm -r producer
          ${compact} libpair.a
          test "$(grep -ac '^#define VALUE 37$' libpair.a)" = 1
          echo 'int second(void); int main(void) { return second() != 37; }' > use.c
          "$ccPath/ftlc" -c use.c -o use.o
          "$ccPath/ftlc" use.o -L. -lpair -o use
          ./use
        '';
      };
    };
}
