# The GNOME 51 desktop that Nixpkgs 26.11 ships, on the staging toolchain, as
# the overlays for legacyPackages.pkgsFilcGnome51. Each overlay has one
# owner while the port is under way, so they can be built in parallel:
#
#   ../common.nix  fixes to Nixpkgs packages shared with the GNOME 46 set
#   ./base.nix     GLib, gobject-introspection, Pango and GTK 3 and 4 at
#                  their Nixpkgs 26.11 versions, replacing the release ports
#   ./js.nix       SpiderMonkey 140 and gjs 1.90
#   ./media.nix    GStreamer 1.28 and its plugins
#   ./desktop.nix  Mesa 26, mutter, GNOME Shell, gnome-session, GDM, the
#                  settings daemon, WebKitGTK and Epiphany
#   ./gdm.nix      GDM 51, the display manager, for Wayland only
#   ./apps.nix     libadwaita, VTE and the GTK 4 applications
#
# The release package set and its ports are unaffected.
[
  (import ../common.nix)
  (import ./base.nix)
  (import ./js.nix)
  (import ./media.nix)
  (import ./webkitgtk.nix)
  (import ./desktop.nix)
  (import ./gdm.nix)
  (import ./apps.nix)
]
