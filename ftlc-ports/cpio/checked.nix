{ ports, ... }:
with ports;
[
  # The checked dispatcher needs the prototype shared by stat and lstat.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/extern.h src/global.c \
        --replace-fail '(*xstat) ();' '(*xstat) (const char *, struct stat *);'
      # Refuse remote tape access before starting a shell. Checked libc
      # cannot reset supplementary groups with initgroups.
      sed -i '/^sys_reset_uid_gid (void)$/,/^}/c\sys_reset_uid_gid (void) { errno = ENOSYS; return "initgroups"; }' lib/rtapelib.c
    '';
  }))
]
