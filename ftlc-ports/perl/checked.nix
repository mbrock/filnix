{ ports, ... }:
with ports;
[
  # PerlIO can use buffered reads and Sys::Syslog has a socket backend.
  # Checked FTLC cannot map shared files or retain openlog's pointer.
  (configure "-Ud_mmap")
  (configure "-Ui_syslog")
  # FTLC's prelude already defines FILE without defining _STDIO_H. Keep
  # Perl's ban on stdio calls but use the same FILE type as perlio.c.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace nostdio.h --replace-fail '!defined(_STDIO_H)' '!defined(EOF) && !defined(_STDIO_H)'
      # Modern Perl headers do not always define the old PATCHLEVEL alias.
      substituteInPlace cpan/Sys-Syslog/Syslog.xs --replace-fail 'PATCHLEVEL < 6' 'PERL_VERSION < 6'
      # FTLC's %Z reads the standard or daylight name according to tm_isdst
      # when tm_zone is null. Copy both names without exposing libc pointers.
      substituteInPlace ext/POSIX/POSIX.xs \
        --replace-fail 'PUSHs(newSVpvn_flags(tzname[0], strlen(tzname[0]), SVs_TEMP));' \
          'struct tm t = {0}; char zone[16];
           size_t n = strftime(zone, sizeof zone, "%Z", &t);
           PUSHs(newSVpvn_flags(zone, n, SVs_TEMP));' \
        --replace-fail 'PUSHs(newSVpvn_flags(tzname[1], strlen(tzname[1]), SVs_TEMP));' \
          't.tm_isdst = 1;
           n = strftime(zone, sizeof zone, "%Z", &t);
           PUSHs(newSVpvn_flags(zone, n, SVs_TEMP));'
      # Filters and call checkers store function pointers as data pointers.
      # Perl's usual intermediate integer loses its checked target.
      substituteInPlace perl.h \
        --replace-fail 'FPTR2DPTR(t,p) ((t)PTR2nat(p))' 'FPTR2DPTR(t,p) ((t)(p))' \
        --replace-fail 'DPTR2FPTR(t,p) ((t)PTR2nat(p))' 'DPTR2FPTR(t,p) ((t)(p))'
    '';
  }))
]
