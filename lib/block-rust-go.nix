# A Fil-C system rejects Go and unported Rust packages at evaluation time.
# The Fil-Rust ports use a compiler wrapper to separate native build tools
# from the code that runs on the system. Native buildPackages keep their
# own stdenv, so this check does not apply to them.
#
# Servers whose processes share memory that holds pointers are refused the
# same way: the PostgreSQL server here, nginx in ports.nix. Fil-C
# keeps each pointer's capability in the process's own shadow memory, so a
# pointer one process stores in shared memory has none in another
# (docs/nixos-userland.md). Their client libraries, such as libpq, are
# separate packages and stay Fil-C.
{ lib, stdenvAdapters }:
let
  compiler =
    attrs:
    let
      names = map lib.getName (
        lib.filter lib.isDerivation (attrs.nativeBuildInputs or [ ])
      );
      isRust = n: n == "rustc" || n == "cargo" || lib.hasSuffix "-cargo" n;
    in
    if (attrs.pname or null) == "postgresql" then
      "PostgreSQL"
    else if
      lib.any isRust names
      || (
        (attrs.cargoDeps or null) != null
        && !(attrs.env ? RUSTC_WRAPPER && lib.elem "filc-rustc" names)
      )
    then
      "Rust"
    else if lib.elem "go" names then
      "Go"
    else
      null;
in
stdenvAdapters.overrideMkDerivationArgs (
  old:
  let
    blocked = compiler old;
  in
  {
    # Only the problem's presence depends on the inputs, not the shape of
    # meta: deciding the shape from nativeBuildInputs recurses.
    meta = (old.meta or { }) // {
      problems =
        (old.meta.problems or { })
        // lib.optionalAttrs (blocked != null) {
          filc = {
            kind = "broken";
            message =
              let
                name =
                  if blocked == "PostgreSQL" then
                    "postgresql_${lib.versions.major old.version}"
                  else
                    old.pname or (lib.getName (old.name or "it"));
                why =
                  if blocked == "PostgreSQL" then
                    "${blocked} cannot be Fil-C: its processes share memory that holds pointers, and a Fil-C pointer's capability does not cross processes."
                  else if blocked == "Rust" then
                    "This package does not use Fil-Rust."
                  else
                    "${blocked} has no Fil-C target.";
              in
              "${why} Take the native build instead, with filc.native = native: { inherit (native) ${name}; }; in your system's configuration, or leave it out.";
          };
        };
    };
  }
)
