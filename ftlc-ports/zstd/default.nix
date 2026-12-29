{ ports, final, ... }:
with ports;
[
  # Only the zstdgrep and zstdless scripts need shell tools. Target Bash
  # fails to build, and target grep pulls in glibc through libiconv.
  (arg {
    inherit (final.buildPackages) bashNonInteractive gnugrep;
    doCheck = true;
  })
]
