{ ports, final, ... }:
with ports;
[
  (use (old: {
    buildInputs = old.buildInputs ++ [ final.libiconv ];
    # Checked sscanf lacks scansets. Feed the same cases to the test's
    # two-column parser, which uses bounded %s conversions.
    preConfigure = (old.preConfigure or "") + ''
      sed "/^checkPublicSuffix(/ { s/^checkPublicSuffix(//; s/);$//; s/,/ /; s/'//g; }" \
        ${final.publicsuffix-list}/share/publicsuffix/test_psl.txt > cases.txt
      mesonFlagsArray+=("-Dpsl_testfile=$PWD/cases.txt")
    '';
  }))
]
