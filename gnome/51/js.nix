# See ./default.nix for what this overlay owns.
final: prev: {
  spidermonkey_140 = final.callPackage ./spidermonkey.nix {
    nixpkgsPatches = prev.spidermonkey_140.patches;
  };

  gjs = final.callPackage ./gjs.nix { };
}
