{ ports, final, ... }:
with ports;
[
  (arg {
    enableCrypt = false;
    enableThreading = false;
  })
  # FTLC embeds libc. Check declarations in its virtual headers rather than
  # reading symbols with nm or linking dummy function declarations.
  (configure "-Uusenm")
  # Configure accepts its first trial declaration even though FTLC takes
  # an address buffer, not an in_addr_t value.
  (configure "-Dnetdb_host_type=const void *")
  (configure "-Dnetdb_hlen_type=unsigned")
  (patch ./configure.patch)
  (use (old: {
    postPatch = old.postPatch + ''
      # FTLC defines FILE without defining _STDIO_H. Keep Perl's ban on
      # stdio calls but use the same FILE type as perlio.c.
      substituteInPlace nostdio.h --replace-fail '!defined(_STDIO_H)' '!defined(EOF) && !defined(_STDIO_H)'

      # Grepping FTLC's preprocessor output misses typedefs, so Configure
      # falls back to 32-bit string lengths and 16-bit user and group IDs.
      substituteInPlace Configure \
        --replace-fail 'if $contains $type temp.E' \
          'echo "$type value;" >> temp.c; if $cc -fsyntax-only $ccflags temp.c'

      # Redeclaring tzname hides FTLC's built-in definition from time.h.
      # Linux names the controlling terminal /dev/tty even without ctermid.
      substituteInPlace ext/POSIX/POSIX.xs \
        --replace-fail 'extern char *tzname[];' "" \
        --replace-fail 's = (char *) safemalloc((size_t) L_ctermid);' 's = savepv("/dev/tty");' \
        --replace-fail 'RETVAL = ctermid(s);' 'RETVAL = s;'

      # POSIX.xs checks for macros, but FTLC supplies wait status functions.
      for name in WEXITSTATUS WIFEXITED WIFSIGNALED WIFSTOPPED WSTOPSIG WTERMSIG; do
        sed -i "/^#    include <sys\/wait.h>/a #define $name $name" ext/POSIX/POSIX.xs
      done

      # FTLC's -E leaves errno.h unexpanded. Only the Errno generator needs
      # the native preprocessor to enumerate the Linux x86-64 error numbers.
      substituteInPlace ext/Errno/Errno_pm.PL \
        --replace-fail 'my @files = get_files();' 'my @files = ("${final.buildPackages.stdenv.cc.libc.dev}/include/errno.h");' \
        --replace-fail '$Config{cc} -E -dM' '${final.buildPackages.stdenv.cc}/bin/cc -E -dM' \
        --replace-fail '$cppstdin = $Config{cppstdin};' '$cppstdin = "${final.buildPackages.stdenv.cc}/bin/cc -E -P";'
    '';
    postInstall = old.postInstall + ''
      "$out/bin/perl" -MConfig -MErrno=ENOENT -MPOSIX -MIO::Compress::Gzip=gzip -MIO::Uncompress::Gunzip=gunzip -e '
        die if $Config{usedl} eq "define" || $Config{sizesize} != 8;
        die unless $Config{uidsize} == 4 && $Config{gidsize} == 4;
        die unless POSIX::WIFEXITED(7 << 8) && POSIX::WEXITSTATUS(7 << 8) == 7;
        open my $fh, "<", "missing/file" and die;
        die unless $! == ENOENT;
        my $text = POSIX::ctermid();
        gzip \$text => \my $compressed or die;
        gunzip \$compressed => \my $plain or die;
        die unless $plain eq "/dev/tty";
      '
    '';
  }))
]
