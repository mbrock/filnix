{ ports, ... }:
[
  (ports.use {
    doCheck = true;
    checkTarget = "test";
  })
]
