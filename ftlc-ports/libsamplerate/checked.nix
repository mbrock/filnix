{ ports, ... }:
with ports;
[
  # Only the example programs need libsndfile and its audio codecs.
  (use (_: { propagatedBuildInputs = [ ]; }))
]
