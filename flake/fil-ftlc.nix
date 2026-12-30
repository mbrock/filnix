# Checked FTLC compiles translation units as FTLC source archives and replays
# them at link time with --pizlo-object, then links the checked object against
# either FUGC or the small collector via ftlc-ptr-link.
{
  mkPkgsFilc,
  filcc-staging,
  collector ? "fugc",
  crossOverlays ? [ ],
}:
assert builtins.elem collector [
  "fugc"
  "small"
];
mkPkgsFilc {
  crossOverlays = [
    (final: prev: {
      ftlc = final.stdenv.cc.cc;
      # FTLC supplies its own libc, so glibc's iconv.h has no implementation.
      libiconv = final.libiconvReal;
      # The GC and static-module patches target CPython 3.14, not the
      # Fil-C port's 3.12. Use the patched interpreter for its scope too.
      python3 = prev.python314;
      python314 = final.python3;
      python3Packages = prev.lib.dontRecurseIntoAttrs final.python3.pkgs;
      perl5 = final.perl;
      perl5Packages = final.perl.pkgs;
      perlPackages = prev.lib.dontRecurseIntoAttrs final.perl5Packages;
      # runtimeShell needs the same configure probes and pointer fixes.
      bashNonInteractive = final.bash.override { interactive = false; };
    })
    # Nixpkgs passes the target's -static to native GCC too. These packages
    # build generators with GCC, whose libc has no static archive. FTLC
    # already links target archives statically without this flag.
    (
      final: prev:
      prev.lib.genAttrs [ "gmp" "busybox" "toybox" "libcap" "libpsl" ] (
        name:
        prev.${name}.overrideAttrs (old: {
          env = old.env // {
            NIX_CFLAGS_LINK = prev.lib.removeSuffix " -static" old.env.NIX_CFLAGS_LINK;
          };
        })
      )
    )
    (import ../ftlc-ports "common.nix")
    (import ../ftlc-ports "checked.nix")
  ]
  ++ crossOverlays;
  checkedStdenv =
    { buildPackages, baseStdenv }:
    let
      baseFtlc = buildPackages.callPackage ../packages/ftlc.nix { };
      baseFtlcPtr =
        buildPackages.callPackage ../compiler/ftlc/checked/compiler.nix
          {
            ftlc = baseFtlc;
            inherit filcc-staging;
          };
      # FTLC replays each translation unit at link time, after Nix has
      # removed the library's build tree. Add the archive, callback, word-slice
      # and deferred-dispatch patches on top of ftlc-ptr.
      compiler = baseFtlcPtr.overrideAttrs (old: {
        patches = (old.patches or [ ]) ++ [
          ../packages/ftlc-archive-headers.patch
          ../packages/ftlc-callbacks.patch
          ../packages/ftlc-word-slices.patch
          ../packages/ftlc-ptr-defer-dispatch.patch
        ];
        postCheck = (old.postCheck or "") + ''
          mkdir private
          echo '#define ANSWER 37' > private/value.h
          printf '#include "value.h"\nint answer(void) { return ANSWER; }\n' > private/value.c
          build/ftlc -c private/value.c -o value.o
          ar rcs libanswer.a value.o
          rm -r private value.o
          # The source scan cannot see which archive member the macro calls.
          echo '#define query answer' > public.h
          printf '#include "public.h"\nint query(void); int main(void) { return query() != 37; }\n' > consumer.c
          build/ftlc --pizlo-stack consumer.c -L. -lanswer -o consumer
          ./consumer

          # gnulib's wchar.h probe rewrites the included file between units.
          echo '#include "generated.c"' > first.c
          cp first.c second.c
          echo 'int zero(void); int main(void) { return zero(); }' > generated.c
          build/ftlc -c first.c
          echo 'int zero(void) { return 0; }' > generated.c
          build/ftlc -c second.c
          build/ftlc --pizlo-stack first.o second.o -o rewritten
          ./rewritten
          rm generated.c
          build/ftlc --pizlo-stack second.o first.o -o removed
          ./removed

          # Only the initializer references the archive member. Its
          # constructor must run even if nobody calls the callback.
          cat > cb_member.c <<'EOF'
          extern int ran;
          __attribute__((constructor)) static void init(void) { ran = 37; }
          int cb_member(int x) { return x; }
          EOF
          cat > cb_table.c <<'EOF'
          extern int cb_member(int);
          int (*cb_ptr)(int) = cb_member;
          int ran;
          int main(void) { return ran != 37; }
          EOF
          build/ftlc -c cb_member.c -o cb_member.o
          ar rcs libcb_member.a cb_member.o
          build/ftlc -c cb_table.c -o cb_table.o
          build/ftlc --pizlo-stack cb_table.o -L. -lcb_member -o cb_table
          ./cb_table

          # An early unit calls through a pointer supplied by a later unit.
          echo 'int apply(int (*f)(int)) { return f(7); }' > apply.c
          cat > later.c <<'EOF'
          int apply(int (*)(int));
          static int triple(int x) { return 3 * x; }
          int main(void) { return apply(triple) != 21; }
          EOF
          build/ftlc --pizlo-stack apply.c later.c -o dispatch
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
          build/ftlc --pizlo-stack -O2 word.c -o word
          ./word
        '';
      });
      # Some configure scripts accept --enable-shared but ignore the
      # --disable-shared that Nixpkgs appends for static targets.
      staticStdenv = buildPackages.stdenvAdapters.overrideMkDerivationArgs (args: {
        configureFlags = builtins.filter (
          flag: flag != "--enable-shared" && flag != "--disable-static"
        ) (args.configureFlags or [ ]);
      }) baseStdenv;
      compact = "${buildPackages.python3}/bin/python3 ${../packages/ftlc-compact.py}";
      expectedNeed = if collector == "fugc" then "libpizlo.so" else "libc.so.6";
    in
    staticStdenv.override {
      cc = buildPackages.wrapCCWith {
        # lib.getExe stdenv.cc must find the unprefixed driver as well.
        name = "fil-ftlc-${collector}";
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

          mkdir -p "$out/libexec"
          cat > "$out/libexec/fil-ftlc" <<EOF
          #!${buildPackages.runtimeShell}
          set -euo pipefail

          ftlc="$ccPath/ftlc"
          linker="$ccPath/ftlc-ptr-link"
          collector="${collector}"

          orig=("\$@")
          no_link=0
          has_input=0
          dst="a.out"
          args=()

          while [ \$# -gt 0 ]; do
            a=\$1
            shift
            case "\$a" in
              -Wl,--version)
                # Meson queries the final linker without compiling an object.
                exec ${buildPackages.stdenv.cc.bintools.bintools_bin}/bin/ld --version
                ;;
              -c|-E|-S|-M|-MM|-fsyntax-only|-shared|--version|-version|-V|-dumpversion|-dumpmachine|-dumpspecs|-dumpfullversion|-print-*|--help|-help)
                no_link=1
                ;;
              -x*-header)
                no_link=1
                ;;
              -x)
                args+=("\$a")
                if [ \$# -gt 0 ]; then
                  case "\$1" in
                    *-header) no_link=1 ;;
                  esac
                  args+=("\$1")
                  shift
                fi
                continue
                ;;
              -o)
                if [ \$# -gt 0 ]; then
                  dst=\$1
                  shift
                else
                  args+=("\$a")
                fi
                continue
                ;;
              -o?*)
                dst=\''${a#-o}
                continue
                ;;
              -I|-isystem|-iquote|-idirafter|-include|-imacros|-D|-U|-L|-MT|-MQ|-MF|-u|-T|-Xlinker|-Xpreprocessor|-Xassembler|--param|-target|-B|--sysroot|-mllvm|--embed-dir|--embed-directory|-macro-prefix-map|-aux-info|-e|-h|-soname|-rpath|-dynamic-linker)
                args+=("\$a")
                if [ \$# -gt 0 ]; then
                  args+=("\$1")
                  shift
                fi
                continue
                ;;
              -l)
                has_input=1
                args+=("\$a")
                if [ \$# -gt 0 ]; then
                  args+=("\$1")
                  shift
                fi
                continue
                ;;
              -l?*)
                has_input=1
                args+=("\$a")
                continue
                ;;
              --)
                args+=("\$a")
                while [ \$# -gt 0 ]; do
                  has_input=1
                  args+=("\$1")
                  shift
                done
                break
                ;;
              -?*)
                args+=("\$a")
                continue
                ;;
              *)
                has_input=1
                args+=("\$a")
                continue
                ;;
            esac
            args+=("\$a")
          done

          if [ "\$no_link" = 1 ] || [ "\$has_input" = 0 ]; then
            exec "\$ftlc" "\''${orig[@]}"
          fi

          tmp=\$(${buildPackages.coreutils}/bin/mktemp "\''${TMPDIR:-/tmp}/fil-ftlc.XXXXXX.o")
          tmp_out=""
          cleanup() {
            ${buildPackages.coreutils}/bin/rm -f -- "\$tmp" \''${tmp_out:+"\$tmp_out"}
          }
          trap cleanup EXIT

          "\$ftlc" "\''${args[@]}" --pizlo-object -o "\$tmp"
          if [ "\$dst" = /dev/null ]; then
            tmp_out=\$(${buildPackages.coreutils}/bin/mktemp "\''${TMPDIR:-/tmp}/fil-ftlc-out.XXXXXX")
            ${buildPackages.coreutils}/bin/env -i PATH="\$PATH" TMPDIR="\''${TMPDIR:-/tmp}" "\$linker" "\$collector" "\$tmp" "\$tmp_out"
          else
            ${buildPackages.coreutils}/bin/env -i PATH="\$PATH" TMPDIR="\''${TMPDIR:-/tmp}" "\$linker" "\$collector" "\$tmp" "\$dst"
          fi
          EOF
          chmod +x "$out/libexec/fil-ftlc"

          wrap ftlc "$wrapper" "$out/libexec/fil-ftlc"
          ln -s ftlc "$out/bin/fil-ftlc-${collector}"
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

          # Verify archived headers, compaction, collector runtime linkage and OOB trapping.
          mkdir producer
          (
            cd producer
            echo '#define VALUE 37' > shared.h
            for name in first second; do
              printf '#include "shared.h"\nint %s(void) { return VALUE; }\n' "$name" > "$name.c"
              "$out/libexec/fil-ftlc" -c "$name.c" -o "$name.o"
            done
            ${buildPackages.buildPackages.binutils}/bin/ar rcs ../libpair.a first.o second.o
          )
          rm -r producer
          ${compact} libpair.a
          test "$(grep -ac '^#define VALUE 37$' libpair.a)" = 1
          cat > use.c <<'EOF'
          int second(void);
          int main(int argc, char **argv) {
            int a[2] = { 10, second() };
            return a[argc] != 37;
          }
          EOF
          "$out/libexec/fil-ftlc" -c use.c -o use.o
          "$out/libexec/fil-ftlc" use.o -L. -lpair -o use
          ./use
          ${buildPackages.buildPackages.binutils}/bin/readelf -d use | grep -Fq '[${expectedNeed}]'
          ulimit -c 0
          status=0
          ./use x || status=$?
          test "$status" = 132
        '';
      };
    };
}
