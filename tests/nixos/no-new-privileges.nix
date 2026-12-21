# A login shell cannot gain privileges by executing a file. An administrator
# can still ask PID 1 to run a separate process as root.
{ ... }:
{
  name = "no-new-privileges";
  nodes.machine = { pkgs, ... }: {
    imports = [ ../../nixos/no-new-privileges.nix ];
    # The switch-root exec replaces PID 1's threads. Save their flags in
    # /run while we can still see the original thread-group leader.
    boot.initrd.systemd.storePaths = [
      pkgs.runtimeShell
      "${pkgs.gnugrep}/bin/grep"
    ];
    boot.initrd.systemd.services.check-no-new-privileges = {
      wantedBy = [ "initrd.target" ];
      before = [ "initrd.target" ];
      serviceConfig = {
        Type = "oneshot";
        ExecStart = "${pkgs.runtimeShell} -c '${pkgs.gnugrep}/bin/grep -H ^NoNewPrivs: /proc/1/task/*/status'";
        StandardOutput = "file:/run/initrd-nnp";
      };
    };
    users.users.alice = {
      isNormalUser = true;
      password = "foobar";
      extraGroups = [ "wheel" ];
    };
    users.users.bob.isNormalUser = true;
    services.openssh.enable = true;
    environment.systemPackages = [ pkgs.libcap ];
    # Only this disposable VM grants wheel passwordless administration.
    security.polkit.enable = true;
    security.polkit.extraConfig = ''
      polkit.addRule(function(action, subject) {
        if (action.id == "org.freedesktop.systemd1.manage-units" && subject.isInGroup("wheel"))
          return polkit.Result.YES;
      });
    '';
  };
  testScript = ''
    machine.wait_for_unit("multi-user.target")
    with subtest("Every thread of PID 1 has NoNewPrivs in the initrd"):
        statuses = machine.succeed("cat /run/initrd-nnp").splitlines()
        print(statuses)
        assert any(line.startswith("/proc/1/task/1/status:") for line in statuses), statuses
        assert all(line.split()[-1] == "1" for line in statuses), statuses

    with subtest("The console login inherits PID 1's restriction"):
        machine.succeed("grep -Eq '^NoNewPrivs:[[:space:]]+1$' /proc/1/status")
        machine.succeed("test ! -e /run/wrappers/bin")
        machine.wait_until_tty_matches("1", "login: ")
        machine.send_chars("alice\n")
        machine.wait_until_tty_matches("1", "Password: ")
        machine.send_chars("foobar\n")
        machine.wait_until_succeeds("pgrep -u alice -x bash", timeout=30)
        machine.succeed("grep -Eq '^NoNewPrivs:[[:space:]]+1$' /proc/$(pgrep -u alice -x bash)/status")

    with subtest("SSH key login inherits the same restriction"):
        machine.wait_for_open_port(22)
        machine.succeed("ssh-keygen -q -t ed25519 -N \"\" -f /root/test-key")
        machine.succeed("install -d -o bob -m 700 /home/bob/.ssh")
        machine.succeed("install -o bob -m 600 /root/test-key.pub /home/bob/.ssh/authorized_keys")
        ssh = "ssh -n -o BatchMode=yes -o StrictHostKeyChecking=accept-new -i /root/test-key bob@localhost"
        assert machine.succeed(f"{ssh} id -un").strip() == "bob"
        assert machine.succeed(f"{ssh} grep ^NoNewPrivs: /proc/self/status").split() == ["NoNewPrivs:", "1"]

    with subtest("Even a root-owned setuid program cannot change Bob's uid"):
        machine.succeed("mkdir /probe && mount -t tmpfs -o suid,exec tmpfs /probe")
        assert "nosuid" not in machine.succeed("findmnt -no OPTIONS /probe")
        machine.succeed("install -m 4755 $(type -P id) /probe/id && test -u /probe/id")
        uid = machine.succeed("id -u bob").strip()
        assert uid != "0" and machine.succeed(f"{ssh} /probe/id -u").strip() == uid

    with subtest("File capabilities cannot grant Bob a capability either"):
        machine.succeed("install $(type -P grep) /probe/grep && setcap cap_net_bind_service=ep /probe/grep")
        assert "cap_net_bind_service=ep" in machine.succeed("getcap /probe/grep")
        caps = machine.succeed(f"{ssh} /probe/grep ^CapEff: /proc/self/status")
        assert int(caps.split()[-1], 16) == 0, caps
        machine.succeed("umount /probe")

    with subtest("PID 1 starts a root process for Alice but refuses Bob"):
        machine.succeed("systemctl start polkit")
        machine.succeed("grep -q libpizlo /proc/$(systemctl show -p MainPID --value polkit)/maps")
        machine.send_chars("(id -un; run0 --pipe -n id -un; id -un) > result && mv result done\n")
        machine.wait_for_file("/home/alice/done", timeout=30)
        assert machine.succeed("cat /home/alice/done").split() == ["alice", "root", "alice"]
        denial = machine.fail(f"{ssh} run0 --pipe -n id -u 2>&1")
        assert "Access denied" in denial, denial

    with subtest("Every userspace thread has NoNewPrivs"):
        print(machine.succeed("filc-nnp"))
  '';
}
