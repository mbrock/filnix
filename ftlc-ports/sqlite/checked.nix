{ ports, ... }:
with ports;
[
  # Fil-C's ports.nix enables interactive = true, which pulls in readline and
  # ncurses. Keep sqlite standalone like pkgsFtlc until those build checked.
  (arg { interactive = false; })
  # Use buffered file I/O and rollback journals, as in ftlc-ptr.sqlite.
  (addCFlag "-DSQLITE_MAX_MMAP_SIZE=0 -DSQLITE_OMIT_WAL")
  # Use the shell's HOME fallback instead of a native passwd record.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/shell.c.in --replace-fail 'pwent=getpwuid(uid)' 'pwent=NULL'
      # FTLC declares geteuid with an int return type. The dispatch table
      # must use that exact prototype, even when uid_t has the same width.
      substituteInPlace src/os_unix.c --replace-fail 'uid_t(*)(void)' 'int(*)(void)'
    '';
  }))
]
