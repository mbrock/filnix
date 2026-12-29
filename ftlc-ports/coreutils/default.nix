{ ports, ... }:
with ports;
[
  # Use the bundled mini-gmp. FTLC lacks the descriptor-based xattr API.
  (arg {
    gmpSupport = false;
    aclSupport = false;
    attrSupport = false;
  })
  (configure "gl_cv_header_wchar_h_correct_inline=yes")
  (configure "--disable-xattr")
  (configure "--disable-acl")
  # These headers exist but lack the records and variables gnulib needs.
  (configure "ac_cv_header_utmp_h=no")
  (configure "ac_cv_header_utmpx_h=no")
  (configure "ac_cv_header_sys_mtio_h=no")
  (configure "ac_cv_header_sys_single_threaded_h=no")
  (configure "ac_cv_type_getgroups=gid_t")
  (configure "ac_cv_func_strerror_r_char_p=no")
  (configure "gt_cv_func_uselocale_works=no")
  (configure "gl_cv_func_fclose_stdin=no")
  (use (old: {
    env = old.env // {
      NIX_CFLAGS_COMPILE = ''-Wno-error=format-security -DMOUNTED="/proc/mounts" -DPOLLRDBAND=0x80'';
    };
    postPatch = old.postPatch + ''
      # FTLC advertises the rotate builtins but only the shift fallback works.
      sed -i '/__has_builtin (__builtin_stdc_rotate_/s/if .*/if 0/' lib/stdbit.in.h
      sed -i 's/^#if defined (FILE)/#if defined (EOF)/' lib/mini-gmp.h
      # Use strerror directly. FTLC redirects strerror_r under _GNU_SOURCE.
      substituteInPlace lib/error.c --replace-fail \
        '#if _LIBC || GNULIB_STRERROR_R_POSIX || defined HAVE_STRERROR_R' '#if 0'
      # The single-binary build compiles even the unselected applets.
      sed -i '/^@SINGLE_BINARY_TRUE@\s*src\/libsinglebin_\(hostid\|pinky\|users\|who\)\.a /d' Makefile.in
      # No thread-local locale names are needed with uselocale disabled.
      sed -i '/^@GL_COND_OBJ_GETLOCALENAME_L_UNSAFE_LIMITED_TRUE@am__objects_/d' Makefile.in

      # FTLC exposes its stream definitions in the compiler's prelude.
      cp ${./gnulib-stdio.c} lib/fseterr.c
      sed -i '/OBJEXT).*:/!s@lib/libcoreutils_a-f\(purge\|reading\|readahead\)\.$(OBJEXT)@@g' Makefile.in
      # FTLC's fflush leaves stdin read-ahead in place. Restore the shared
      # descriptor offset before closing it, e.g. for consecutive od -N reads.
      substituteInPlace lib/fclose.c --replace-fail '&& fflush (fp))' \
        '&& (fp == stdin ? fseeko (fp, 0, SEEK_CUR) : fflush (fp)))'
    '';
  }))
]
