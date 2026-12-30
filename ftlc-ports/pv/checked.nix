{ ports, ... }:
with ports;
[
  # Checked argument and environment strings do not share a writable buffer.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/main/main.c --replace-fail 'initproctitle(argc, argv);' '/* Leave the process title alone. */'
    '';
  }))
]
