{ ports, ... }:
with ports;
[
  (addCFlag "-DACC_CFG_NO_SYSCALL=1")
  # Autoconf calls the ten-argument initializer with no arguments. The
  # program itself links the same library and calls lzo_init at startup.
  (configure "ac_cv_lib_lzo2___lzo_init_v2=yes")
]
