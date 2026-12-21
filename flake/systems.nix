# This file exposes the system-independent flake outputs for Filnix, including
# the default overlay, the NixOS and finix modules, the Fil-C nixosSystem
# helper, and the reference machine configurations.
{
  self,
  nixpkgs,
  finix,
  nixlib,
  x86Pkgs,
}:
{
  overlays.default = import ../ports/overlay.nix x86Pkgs;

  # A NixOS or finix system whose `pkgs` is the Fil-C package set;
  # see lib/filc-system.nix and docs/nixos.md.
  nixosModules = {
    default = import ../nixos { filnix = self; };
    # The base machine of the images; see nixos/base.nix.
    base = import ../nixos/base.nix { filnix = self; };
    noNewPrivileges = import ../nixos/no-new-privileges.nix;
  };

  finixModules.default = import ../finix { filnix = self; };

  # A Fil-C NixOS, with the NixOS modules of filnix's own Nixpkgs:
  # the Fil-C ports (systemd's above all) are built and tested
  # against those, not against another release's.
  lib.nixosSystem =
    args:
    import "${nixpkgs}/nixos/lib/eval-config.nix" (
      {
        system = null;
      }
      // args
      // {
        modules = [
          self.nixosModules.default
          { filc.enable = nixlib.mkDefault true; }
        ]
        ++ args.modules or [ ];
      }
    );

  nixosConfigurations = {
    base = self.lib.nixosSystem {
      modules = [ self.nixosModules.base ];
    };
    # The same machine on EC2, for the public AMI; see nixos/amazon.nix.
    amazon = self.lib.nixosSystem {
      modules = [ (import ../nixos/amazon.nix { filnix = self; }) ];
    };
    # https://filc.less.rest, on that AMI; see nixos/demo-wiki.nix.
    demo-wiki = self.lib.nixosSystem {
      modules = [ (import ../nixos/demo-wiki.nix { filnix = self; }) ];
    };
  };

  # The finix machine with a Fil-C userland; see finix/demo.nix.
  finixConfigurations.filc-demo = (import finix).lib.finixSystem {
    lib = nixlib;
    modules = [
      self.finixModules.default
      "${finix}/modules/virtualisation/qemu.nix"
      ../finix/demo.nix
      { filc.system = "x86_64-linux"; }
    ];
  };
}
