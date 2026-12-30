{ ports, ... }:
with ports;
[
  # A null format only sets the exit status. Avoid the nonliteral format call.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/compare.c --replace-fail 'report_difference (&current_stat_info, NULL);' 'set_exit_status (TAREXIT_DIFFERS);'
    '';
  }))
]
