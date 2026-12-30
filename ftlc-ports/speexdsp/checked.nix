{ ports, ... }:
with ports;
[
  # Use the bundled FFT on both collectors. Small cannot run FFTW's workers.
  (arg { withFftw3 = false; })
  (configure "--disable-sse")
]
