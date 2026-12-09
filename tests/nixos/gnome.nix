# A Fil-C NixOS that starts GNOME Shell 46 (gnome/overlay.nix) on QEMU's
# standard VGA and takes screenshots as it comes up.
#
#   nix build .#nixosTests.gnome
#
# The machine's package set is pkgsFilcGnome, which is built with the
# staging toolchain. With `release = 51` it is pkgsFilcGnome51 instead
# (gnome/51), which has no browser yet, so that machine runs the shell and
# a GTK 4 application. Both sets use the staging toolchain because Mesa's llvmpipe compiles shaders with the
# runtime's LLVM JIT. As in Pizlix, a user logs in on the console and runs
# the shell as the display server, with Pizlix's settings for software
# rendering on bochs-drm.
#
# With `gdm = true` the machine instead boots to GDM, whose greeter is the
# shell in login mode, and GDM logs alice in to a GNOME session that
# gnome-session runs under systemd's user manager.
#
# With `video = true`, the default under GDM, Epiphany also plays a WebM
# clip (VP9 and Opus) through WebKit's GStreamer player. The page reports
# the playback position and decoded frame count back to the web server,
# and the test waits for that report.
{
  pkgs,
  filcModule,
  filnix,
  release ? 46,
  gdm ? false,
  video ? gdm,
}:
let
  gnome51 = release == 51;
  # The test name, such as filc-gnome51-gdm.
  suffix = (if gnome51 then "51" else "") + (if gdm then "-gdm" else "");
  # Under GDM the shell logs to the journal: the greeter as the gdm user,
  # the session as alice.
  shellLog =
    if gdm then
      "journalctl -b --no-pager -o cat -u display-manager _UID=132 + _UID=1000"
    else
      "cat /tmp/gnome-shell.log";
in
pkgs.testers.runNixOSTest {
  name = "filc-gnome${suffix}";
  node.pkgsReadOnly = false;

  nodes.machine =
    { lib, pkgs, ... }:
    let
      # A test CA and a certificate for filc.test that it signs.
      testTls =
        pkgs.buildPackages.runCommand "filc-test-tls"
          { nativeBuildInputs = [ pkgs.buildPackages.openssl ]; }
          ''
            mkdir $out && cd $out
            openssl req -x509 -newkey rsa:2048 -nodes -days 3650 \
              -subj "/CN=Fil-C test CA" -keyout ca.key -out ca.crt
            openssl req -newkey rsa:2048 -nodes -subj "/CN=filc.test" \
              -keyout server.key -out server.csr
            printf 'subjectAltName=DNS:filc.test\nextendedKeyUsage=serverAuth\n' > ext
            openssl x509 -req -in server.csr -CA ca.crt -CAkey ca.key \
              -CAcreateserial -days 3650 -extfile ext -out server.crt
            chmod 644 server.key
          '';
    in
    {
      imports = [ filcModule ];
      config = lib.mkMerge [
        {
          filc.enable = true;
          nixpkgs.pkgs =
            lib.mkForce
              filnix.legacyPackages.x86_64-linux.${
                if gnome51 then "pkgsFilcGnome51" else "pkgsFilcGnome"
              };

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
          # Cantarell is GNOME 46's interface font, Adwaita Sans GNOME 51's.
          fonts.packages = [
            pkgs.buildPackages.dejavu_fonts
            (
              if gnome51 then
                pkgs.buildPackages.adwaita-fonts
              else
                pkgs.buildPackages.cantarell-fonts
            )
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
                  # Epiphany holds every page load until it has fetched its
                  # ad-block filters, and the VM has no network.
                  settings."org/gnome/epiphany/web".enable-adblock = false;
                }
              ];

              # The browser loads the test page over HTTPS from lighttpd on
              # this machine, as filc.test, with a certificate from a test CA
              # that the system trusts. The certificates are data, made on
              # the build machine.
              networking.hosts."127.0.0.1" = [ "filc.test" ];
              security.pki.certificateFiles = [ "${testTls}/ca.crt" ];
              services.lighttpd = {
                enable = true;
                document-root = "/etc/filc-web";
                extraConfig = ''
                  server.modules += ("mod_openssl")
                  $SERVER["socket"] == ":443" {
                    ssl.engine = "enable"
                    ssl.pemfile = "${testTls}/server.crt"
                    ssl.privkey = "${testTls}/server.key"
                  }
                '';
              };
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
          ]
          ++ lib.optionals (!gnome51) [
            # GNOME Web, the browser.
            pkgs.epiphany
            # WebKit's own MiniBrowser, the first browser window.
            # GTK reads its text scaling from GSettings. Without the schema,
            # gtk-xft-dpi stays -1 and WebKit's text zoom, dpi / 96, makes
            # every font its 9-pixel minimum. Real apps get this from
            # wrapGAppsHook4.
            (pkgs.writeShellScriptBin "minibrowser" ''
              export XDG_DATA_DIRS=${pkgs.gsettings-desktop-schemas}/share/gsettings-schemas/${pkgs.gsettings-desktop-schemas.name}''${XDG_DATA_DIRS:+:$XDG_DATA_DIRS}
              exec ${pkgs.webkitgtk_6_0}/libexec/webkitgtk-6.0/MiniBrowser "$@"
            '')
          ];
          # The VM has no network, so the browser loads this page. Its script,
          # gradient and inline SVG exercise JavaScriptCore and WebKit's
          # renderer.
          environment.etc."filc-web/index.html".text = ''
            <!doctype html>
            <html><head><meta charset="utf-8"><title>Fil-C WebKit</title>
            <style>
              body { font-family: Cantarell, sans-serif; margin: 0; padding: 48px;
                     background: linear-gradient(135deg, #1e3c72, #7e5bef); color: white; }
              h1 { font-size: 44px; margin: 0 0 16px; }
              p { font-size: 22px; }
              #js { font-weight: bold; color: #ffe066; }
            </style></head>
            <body>
              <h1>Memory-safe WebKit</h1>
              <p>WebKitGTK 2.44.3, compiled with Fil-C, rendered this page in a NixOS VM.</p>
              <p>JavaScriptCore says: <span id="js">not run</span></p>
              <p>This page came over <span id="proto">?</span></p>
              <svg width="220" height="220" viewBox="0 0 100 100">
                <circle cx="50" cy="50" r="45" fill="#ffffff22" stroke="white" stroke-width="3"/>
                <polygon points="50,12 83,72 17,72" fill="#ffe066"/>
              </svg>
              <script>
                let primes = [];
                for (let n = 2; primes.length < 10; n++)
                  if (primes.every(p => n % p)) primes.push(n);
                document.getElementById("js").textContent =
                  "the first ten primes are " + primes.join(", ");
                document.getElementById("proto").textContent =
                  location.protocol == "https:" ? "HTTPS from " + location.host : location.protocol;
                // GTK draws the window title, so it stays readable even when
                // WebKit's own text rendering is wrong.
                const h1 = document.querySelector("h1");
                document.title = "h1 " + getComputedStyle(h1).fontSize + " tall "
                  + Math.round(h1.getBoundingClientRect().height) + "px, dpr "
                  + window.devicePixelRatio;
              </script>
            </body></html>
          '';
        }
        (lib.mkIf video {
          environment.etc."filc-web/clip.webm".source =
            pkgs.callPackage ../../gnome/tests/clip.nix
              { };
          # The Fil-C runtime records each panic here, from any process,
          # when the directory exists.
          systemd.tmpfiles.rules = [ "d /var/filc/panics 1777 root root -" ];
          # The page reports to the server, whose access log the test reads,
          # once the clip has played for two seconds, or if it fails.
          environment.etc."filc-web/video.html".source = ../../gnome/tests/video.html;
        })
        {
          # GTK 4.24 loads SVG icons, such as gtk4-widget-factory's, through
          # GdkPixbuf's librsvg loader, and aborts when it is missing.
          programs.gdk-pixbuf.modulePackages = lib.optionals gnome51 [ pkgs.librsvg ];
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
  # Until the GNOME 51 shell keeps running, its log matters most.
  + pkgs.lib.optionalString gnome51 ''
    print(machine.succeed("${shellLog} || true"))
    machine.succeed("pgrep -u alice gnome-shell")
  ''
  + (
    if gdm then
      ''
        # The shell's screencast service imports Gst, scans the plugins
        # (writing the registry cache) and, finding no pipewiresrc since this
        # desktop has no PipeWire, exits so the shell hides screen recording.
        machine.succeed("test -s /home/alice/.cache/gstreamer-1.0/registry.x86_64.bin")
        machine.fail("${shellLog} | grep -F 'typelib not found'")

        machine.succeed(
            "su - alice -c 'XDG_RUNTIME_DIR=/run/user/1000 WAYLAND_DISPLAY=wayland-0 "
            "nohup gtk4-widget-factory > /tmp/app.log 2>&1 &'"
        )
        machine.wait_until_succeeds("pgrep -u alice gtk4-widget", timeout=120)
        machine.sleep(90)
        machine.screenshot("3-app")
        print(machine.succeed("cat /tmp/app.log || true"))
        machine.succeed("pgrep -u alice gtk4-widget")
        machine.succeed("pkill -u alice gtk4-widget")
      ''
      # GNOME 51 has no browser until WebKitGTK 2.54 lands.
      + pkgs.lib.optionalString (!gnome51) ''

        machine.wait_for_unit("lighttpd.service")
        machine.succeed(
            "su - alice -c 'XDG_RUNTIME_DIR=/run/user/1000 WAYLAND_DISPLAY=wayland-0 "
            "nohup epiphany https://filc.test/ > /tmp/browser.log 2>&1 &'"
        )
        machine.wait_until_succeeds("pgrep -u alice WebKitWebProces", timeout=120)
        machine.sleep(150)
        # Leave the overview so the window shows at full size.
        machine.send_key("esc")
        machine.sleep(5)
        machine.screenshot("4-browser")
        print(machine.succeed("cat /tmp/browser.log || true"))
        machine.succeed("pgrep -u alice epiphany")
      ''
      + pkgs.lib.optionalString video ''

        # The running Epiphany opens the video page in a new tab.
        machine.succeed(
            "su - alice -c 'XDG_RUNTIME_DIR=/run/user/1000 WAYLAND_DISPLAY=wayland-0 "
            "nohup epiphany https://filc.test/video.html >> /tmp/browser.log 2>&1 &'"
        )
        # Wait for the page's report, or stop at the first Fil-C panic.
        reports = "journalctl -b --no-pager -o cat | grep -E 'GET /report\\?(state=playing|error)'"
        machine.wait_until_succeeds(
            f"test -n \"$(ls -A /var/filc/panics)\" || {reports}", timeout=600
        )
        machine.sleep(10)
        machine.send_key("esc")
        machine.sleep(5)
        machine.screenshot("5-video")
        print(machine.succeed("cat /tmp/browser.log || true"))
        print(machine.succeed("cat /var/filc/panics/* 2>/dev/null || true"))
        report = machine.succeed(f"{reports} || true")
        print(report)
        assert "state=playing" in report, report
        machine.succeed("test -z \"$(ls -A /var/filc/panics)\"")
        machine.succeed("pgrep -u alice WebKitWebProces")
      ''
    else
      ''
        machine.sleep(240)
        machine.screenshot("3-shell-settled")
      ''
      + pkgs.lib.optionalString gnome51 ''

        machine.succeed(
            "su - alice -c 'XDG_RUNTIME_DIR=/run/user/1000 WAYLAND_DISPLAY=wayland-0 "
            "nohup gtk4-widget-factory > /tmp/app.log 2>&1 &'"
        )
        machine.wait_until_succeeds("pgrep -u alice gtk4-widget", timeout=120)
        machine.sleep(90)
        machine.screenshot("4-app")
        print(machine.succeed("cat /tmp/app.log || true"))
        machine.succeed("pgrep -u alice gtk4-widget")
      ''
  )
  + ''

    print(machine.succeed("${shellLog} || true"))
    machine.succeed("pgrep -u alice gnome-shell")
  '';
}
