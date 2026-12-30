{ ports, ... }:
with ports;
[
  (configure "--disable-pma")
  (configure "ac_cv_header_uchar_h=no")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Use checked getopt rather than defining a second set of option globals.
      sed -i '/^[[:space:]]*getopt1\?\.c /d' support/Makefile.am
      # Keep the bundled regex entry points separate from libc's regex ABI.
      sed -i '1i#define regfree gawk_regfree\n#define regcomp gawk_regcomp\n#define regexec gawk_regexec\n#define regerror gawk_regerror' support/regex.h
      # The environment is read-only. Copy the name up to the separator.
      sed -i '/^load_environ()/,/^}/ {
        /val = strchr(var, /a\        sub = make_string(var, val ? (size_t)(val - var) : strlen(var));
        s/\*val++ = .*;/val++;/
        /sub = make_string(var, strlen(var));/d
        /restore .* so that system()/,+2d
      }' main.c
    '';
  }))
]
