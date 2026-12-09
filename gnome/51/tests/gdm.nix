# Starts GDM's daemon in the build sandbox, far enough that it owns
# org.gnome.DisplayManager on a system bus. GDM refuses to run unless it is
# root, so the check maps the builder to root in a user and mount namespace,
# adds the gdm user and group that the NixOS module creates, and runs a
# private system bus there that lets anyone own any name. No greeter starts:
# there is no seat, no logind and no GNOME Shell.
{
  pkgs,
  pkgsFilc,
}:
let
  busConfig = pkgs.writeText "system-bus.conf" ''
    <!DOCTYPE busconfig PUBLIC "-//freedesktop//DTD D-Bus Bus Configuration 1.0//EN"
     "http://www.freedesktop.org/standards/dbus/1.0/busconfig.dtd">
    <busconfig>
      <type>system</type>
      <listen>unix:path=@bus@</listen>
      <auth>EXTERNAL</auth>
      <policy context="default">
        <allow send_destination="*" eavesdrop="true"/>
        <allow eavesdrop="true"/>
        <allow own="*"/>
      </policy>
    </busconfig>
  '';
  session = pkgs.writeShellScript "gdm-session" ''
    set -u
    export PATH=${pkgs.util-linux}/bin:$PATH
    # GDM looks up its user and group, as the NixOS module creates them.
    cp /etc/passwd passwd; cp /etc/group group
    echo "gdm:x:132:132::/run/gdm:/bin/false" >> passwd
    echo "gdm:x:132:" >> group
    mount --bind passwd /etc/passwd
    mount --bind group /etc/group
    bus=$TMPDIR/system_bus_socket
    sed "s|@bus@|$bus|" ${busConfig} > bus.conf
    ${pkgs.dbus}/bin/dbus-daemon --config-file=bus.conf --nofork > bus.log 2>&1 &
    for i in $(seq 1 100); do test -S "$bus" && break; sleep 0.1; done
    export DBUS_SYSTEM_BUS_ADDRESS=unix:path=$bus
    ${pkgsFilc.gdm}/bin/gdm > gdm.log 2>&1 &
    gdm=$!
    for i in $(seq 1 240); do
      if ${pkgs.dbus}/bin/dbus-send --system --print-reply \
          --dest=org.freedesktop.DBus /org/freedesktop/DBus \
          org.freedesktop.DBus.NameHasOwner string:org.gnome.DisplayManager \
          2>/dev/null | grep -q 'boolean true'; then
        kill -0 "$gdm" || break
        ${pkgs.dbus}/bin/dbus-send --system --print-reply \
          --dest=org.gnome.DisplayManager /org/gnome/DisplayManager/Manager \
          org.freedesktop.DBus.Introspectable.Introspect > introspect.xml
        kill "$gdm"
        exit 0
      fi
      kill -0 "$gdm" || break
      sleep 0.5
    done
    exit 1
  '';
in
{
  daemon = pkgs.runCommand "filc-gdm-daemon-check" { } ''
    cd "$TMPDIR"
    if ! ${pkgs.util-linux}/bin/unshare -rm ${session}; then
      cat gdm.log bus.log
      exit 1
    fi
    cat gdm.log
    grep -q 'interface name="org.gnome.DisplayManager.Manager"' introspect.xml
    cp gdm.log $out
  '';
}
