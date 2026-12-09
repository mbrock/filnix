# A Fil-C NixOS that starts GNOME Shell 46 (gnome/overlay.nix) on QEMU's
# standard VGA and takes screenshots as it comes up.
#
#   nix build .#nixosTests.gnome
#
# The machine's package set is pkgsFilcGnome, which is built with the
# staging toolchain, because Mesa's llvmpipe compiles shaders with the
# runtime's LLVM JIT. As in Pizlix, a user logs in on the console and runs
# the shell as the display server, with Pizlix's settings for software
# rendering on bochs-drm.
#
# With `gdm = true` the machine instead boots to GDM, whose greeter is the
# shell in login mode, and GDM logs alice in to a GNOME session that
# gnome-session runs under systemd's user manager.
{
  pkgs,
  filcModule,
  filnix,
  gdm ? false,
}:
let
  # Under GDM the shell logs to the journal: the greeter as the gdm user,
  # the session as alice.
  shellLog =
    if gdm then
      "journalctl -b --no-pager -o cat -u display-manager _UID=132 + _UID=1000"
    else
      "cat /tmp/gnome-shell.log";
in
pkgs.testers.runNixOSTest {
  name = if gdm then "filc-gnome-gdm" else "filc-gnome";
  node.pkgsReadOnly = false;

  nodes.machine =
    { lib, pkgs, ... }:
    {
      imports = [ filcModule ];
      config = lib.mkMerge [
        {
          filc.enable = true;
          nixpkgs.pkgs = lib.mkForce filnix.legacyPackages.x86_64-linux.pkgsFilcGnome;

          # gnome-shell, gjs and llvmpipe together want several GiB under Fil-C.
          virtualisation.memorySize = 6144;
          virtualisation.cores = 4;
          # std VGA is bochs-drm in the guest: a KMS device with no render node.
          virtualisation.qemu.options = [ "-vga std" ];
          boot.initrd.kernelModules = [ "bochs" ];
          services.qemuGuest.enable = lib.mkForce false;

          hardware.graphics.enable = true;
          services.dbus.enable = true;
          services.accounts-daemon.enable = true;
          services.upower.enable = true;
          security.polkit.enable = true;
          # Fonts are data, so they come from the build machine's package set
          # instead of running a Fil-C Python fonttools to build them.
          # Cantarell is GNOME 46's interface font.
          fonts.packages = [
            pkgs.buildPackages.dejavu_fonts
            pkgs.buildPackages.cantarell-fonts
          ];

          users.users.alice = {
            isNormalUser = true;
            password = "foobar";
            extraGroups = [
              "video"
              "input"
            ];
          };
        }
        (
          if gdm then
            {
              services.displayManager.gdm.enable = true;
              services.displayManager.sessionPackages = [ pkgs.gnome-session.sessions ];
              services.displayManager.defaultSession = "gnome";
              services.displayManager.autoLogin = {
                enable = true;
                user = "alice";
              };
              # The NixOS GNOME module starts the shell and session as systemd
              # user units; these provide them.
              systemd.packages = [
                pkgs.gnome-shell
                pkgs.gnome-session
              ];
              services.gnome.gnome-keyring.enable = false;
              # NixOS's wallpaper, which the GNOME module would otherwise set.
              programs.dconf.profiles.user.databases = [
                {
                  settings."org/gnome/desktop/background" =
                    let
                      wallpaper = "file://${pkgs.buildPackages.nixos-artwork.wallpapers.simple-blue}/share/backgrounds/nixos/nix-wallpaper-simple-blue.png";
                    in
                    {
                      picture-uri = wallpaper;
                      picture-uri-dark = wallpaper;
                    };
                }
              ];
              # The display manager turns on NixOS's graphical-desktop defaults.
              # PipeWire and speech-dispatcher are not ported (the shell's volume
              # control uses the PulseAudio client library), and the fonts come
              # from the build machine as below.
              services.pipewire.enable = false;
              services.speechd.enable = false;
              fonts.enableDefaultPackages = false;
            }
          else
            {
              services.getty.autologinUser = "alice";

              # The shell on tty1, logged to a file the test reads.
              programs.bash.loginShellInit = ''
                if [ "$(tty)" = /dev/tty1 ] && [ "$USER" = alice ]; then
                  exec dbus-run-session -- gnome-shell --wayland --display-server \
                    >> /tmp/gnome-shell.log 2>&1
                fi
              '';
            }
        )
        {
          environment.systemPackages = [
            pkgs.gnome-shell
            # gtk4-widget-factory, GTK 4's demo of every widget, is the first
            # application window.
            pkgs.gtk4-demos.dev
          ];
          environment.sessionVariables = {
            GBM_ALWAYS_SOFTWARE = "true";
            NIR_DEBUG = "novalidate";
            MUTTER_DEBUG_DISABLE_HW_CURSORS = "1";
            ADW_DISABLE_PORTAL = "1";
            XDG_SESSION_TYPE = "wayland";
            XDG_CURRENT_DESKTOP = "GNOME";
          };
        }
      ];
    };

  testScript = ''
    machine.wait_for_unit("multi-user.target")
    machine.screenshot("1-booted")
    machine.wait_until_succeeds("pgrep -u alice gnome-shell", timeout=300)
    machine.sleep(60)
    machine.screenshot("2-shell-started")
  ''
  + (
    if gdm then
      ''
        machine.succeed(
            "su - alice -c 'XDG_RUNTIME_DIR=/run/user/1000 WAYLAND_DISPLAY=wayland-0 "
            "nohup gtk4-widget-factory > /tmp/app.log 2>&1 &'"
        )
        machine.wait_until_succeeds("pgrep -u alice gtk4-widget", timeout=120)
        machine.sleep(90)
        machine.screenshot("3-app")
        print(machine.succeed("cat /tmp/app.log || true"))
        machine.succeed("pgrep -u alice gtk4-widget")
      ''
    else
      ''
        machine.sleep(240)
        machine.screenshot("3-shell-settled")
      ''
  )
  + ''

    print(machine.succeed("${shellLog} || true"))
    machine.succeed("pgrep -u alice gnome-shell")
  '';
}
