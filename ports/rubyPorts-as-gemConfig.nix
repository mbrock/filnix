{ pkgs, final }:
let
  inherit (pkgs) lib;

  # Use final.defaultGemConfig to get Fil-C dependencies (like final.libffi)
  baseGemConfig = final.defaultGemConfig;

  portDSL = import ./default.nix { inherit lib pkgs; };
  portList = import ../rubyports.nix { inherit pkgs final; };
  portSpecs = portDSL.normalizePortList portList;

  specToFn =
    spec:
    if spec == { } then
      (_attrs: { })
    else if spec ? attrs && builtins.isFunction spec.attrs then
      spec.attrs
    else
      (_attrs: { });

  composedGemConfig = lib.mapAttrs (
    name: spec:
    let
      ourFn = specToFn spec;
    in
    if baseGemConfig ? ${name} then
      attrs:
      let
        nixpkgsResult = baseGemConfig.${name} attrs;
        attrsWithNixpkgs = attrs // nixpkgsResult;
        ourResult = ourFn attrsWithNixpkgs;
      in
      nixpkgsResult // ourResult
    else
      ourFn
  ) portSpecs;

in
composedGemConfig
