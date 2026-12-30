{ ports, ... }:
with ports;
[
  # The checked archive declares history_init as returning History *, not char.
  (configure "ac_cv_lib_edit_history_init=yes")
  (configure "ac_cv_func_isalpha=yes")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/histedit.c --replace-fail 'optreset = 1; optind = 1;' 'optind = 0;' \
        --replace-fail '_PATH_TMP' '"/tmp/"'
      substituteInPlace src/jobs.c --replace-fail 'waitpid((pid_t)-1, status, flags, NULL)' 'waitpid((pid_t)-1, status, flags)' \
        --replace-fail 's = stpncpy(s, strsignal(st), 32);' 'strncpy(s, strsignal(st), 32); s += strnlen(s, 32);'
      substituteInPlace src/var.c --replace-fail 'putenv((char *)val);' '
        const char *eq = strchr(val, "="[0]);
        if (eq) {
            char *name = strndup(val, eq - val);
            if (!name) sh_error("out of memory");
            setenv(name, eq + 1, 1);
            free(name);
        } else unsetenv(val);'
    '';
  }))
]
