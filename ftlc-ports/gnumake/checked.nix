{ ports, ... }:
with ports;
[
  (configure "--disable-posix-spawn")
  (configure "--disable-load")
  (patch ./checked-jobs.patch)
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/main.c --replace-fail 'putenv (b);' 'setenv ("MAKE_RESTARTS", b + sizeof "MAKE_RESTARTS", 1);'
      # Without HOME, resolve the real user's home rather than the terminal login.
      substituteInPlace lib/glob.c --replace-fail 'success = (name = getlogin ()) != NULL;' 'struct passwd *pw = getpwuid (getuid ()); success = pw && (name = pw->pw_name) != NULL;'
      sed -i '/char \*logname = getlogin ();/,/^            }/c\          struct passwd *p = getpwuid (getuid ()); home_dir = p ? p->pw_dir : 0;' src/read.c
      # Keep Make's private fnmatch and getopt state separate from libc's.
      sed -i 's/\bfnmatch\b/make_fnmatch/g; s/make_fnmatch\.h/fnmatch.h/g' lib/{fnmatch,glob}.c lib/fnmatch.in.h
      sed -i -E 's/\b(optarg|optind|opterr|optopt)\b/make_\1/g; s/reset_makeflags \(enum variable_origin origin\)/reset_makeflags (int origin)/' src/*.[ch]
    '';
  }))
]
