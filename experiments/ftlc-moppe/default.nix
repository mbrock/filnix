{
  fetchFromGitHub,
  ftlc-ptr,
  libxkbcommon,
  linuxHeaders,
  mesa,
  runCommand,
  sbcl,
  sdl3,
  stdenv,
  vulkan-headers,
  vulkan-loader,
}:
let
  compiler = import ./compiler.nix { inherit ftlc-ptr; };
  units = fetchFromGitHub {
    owner = "mpusz";
    repo = "mp-units";
    rev = "f9016a280dcd62a040fa96df762241d6c8d9f633";
    hash = "sha256-qGQn8zqahPmer+4McJXOePTWhbnftzAPIHUCi7F62ro=";
  };
  luv = fetchFromGitHub {
    owner = "mbrock";
    repo = "luv";
    rev = "15bfc8f2895070b74c715ff114961e1f3150d52a";
    hash = "sha256-T67c8LuxlKFvnSGv51Z2WtTQPX8cff/+583V6nrokEA=";
  };
  shaderc =
    runCommand "luv-shaderc"
      {
        nativeBuildInputs = [
          (sbcl.withPackages (p: [
            p.alexandria
            p.closer-mop
          ]))
        ];
      }
      ''
        export HOME=$TMPDIR
        cp -r ${luv} luv
        chmod -R u+w luv
        cd luv
        sbcl --non-interactive --load scripts/build-luv-shaderc.lisp
        install -Dm755 build/luv-shaderc $out/bin/luv-shaderc
      '';
in
stdenv.mkDerivation {
  pname = "ftlc-moppe";
  version = "99ec0aa";
  src = fetchFromGitHub {
    owner = "mbrock";
    repo = "moppe";
    rev = "99ec0aa09d7e9d5c1c268b97f0f078b99087604d";
    hash = "sha256-gkLXNvNxtqdHO9048TFj02yFDrFbIS478kKb4Ihg+vo=";
  };
  passthru = { inherit compiler; };
  nativeBuildInputs = [
    compiler
    shaderc
  ];
  patches = [ ./moppe.patch ];
  postPatch = ''
    cp -r ${units} units
    chmod -R u+w units
    patch -d units -p1 < ${./mp-units.patch}
  '';
  dontConfigure = true;
  dontStrip = true;
  dontPatchELF = true;
  buildPhase = ''
    export FTLC_NOCACHE=1 FTLC_VERIFY_IR=1
    flags=(-std=c++23 -O3 -ffp-contract=off -I. -I${linuxHeaders}/include)
    ftlc "''${flags[@]}" -DNXT_RT_ENABLE_TRACE=0 -Inxt/src \
      -o moppe-runtime-tests \
      tests/test_main.cc tests/runtime/decision_test.cc tests/game/dawn_vote_test.cc \
      tests/runtime/process_test.cc tests/render/{frames,pass_protocol}_test.cc \
      moppe/renderer/core/{frames,frame_queue}.cc
    ftlc "''${flags[@]}" -Iunits/src/{core,systems,utility}/include \
      tests/{test_main,units_test,mat4_test,quaternion_test}.cc \
      third_party/core-math/binary32/*/*.c -o moppe-math-tests

    shaders=$out/share/nhal-shaders
    luv-shaderc --compact --out "$shaders" --target spirv moppe/nhal/demo/shaders/scene.lisp
    ftlc --native-object "''${flags[@]}" -I${vulkan-headers}/include -I${sdl3.dev}/include \
      -I"$shaders" -DMOPPE_NHAL_DEMO_SHADERS=\"$shaders\" \
      moppe/nhal/demo/{main_linux,scene}.cc moppe/nhal/vulkan/vulkan_device.cc -o demo.o
    $CC demo.o ${./push.c} -I${vulkan-headers}/include -L${sdl3.lib}/lib -L${vulkan-loader}/lib \
      -Wl,-rpath-link,${libxkbcommon}/lib -lSDL3 -lvulkan -o nhal-demo
  '';
  doCheck = true;
  checkPhase = ''
    export VK_DRIVER_FILES=${mesa}/share/vulkan/icd.d/lvp_icd.x86_64.json
    ./moppe-runtime-tests > runtime.log
    ./moppe-math-tests > math.log
    grep -Fx '22 tests, 0 failures' runtime.log
    grep -Fx '10 tests, 0 failures' math.log
    timeout 60 ./nhal-demo --capture frame.tga --frames 1
    test "$(stat -c %s frame.tga)" = "$((18 + 1280 * 720 * 4))"
  '';
  installPhase = ''
    install -Dm755 -t "$out/bin" moppe-runtime-tests moppe-math-tests nhal-demo
  '';
}
