{
  lib,
  fetchurl,
  path,
  perl,
  stdenv,
  zlib,
  withSafeAssembly ? false,
  ...
}:
let
  inherit (stdenv.hostPlatform) isStatic;
in
stdenv.mkDerivation rec {
  pname = "openssl";
  version = "3.5.9";

  src = fetchurl {
    url = "https://www.openssl.org/source/openssl-${version}.tar.gz";
    hash = "sha256-YD9WAuLu8A13+9Qp003NWCK7MBdXobyc2yTGcPHrhZo=";
  };

  # NIX_SSL_CERT_FILE overrides the default CA file, as in Nixpkgs.
  # The assembly forwarders call the Fil-C runtime, which static FTLC
  # objects cannot link. The portable C build uses upstream C sources.
  patches = lib.optional (!isStatic) ./patch/openssl-3.5.9.patch ++ [
    "${path}/pkgs/development/libraries/openssl/3.5/nix-ssl-cert-file.patch"
  ];

  outputs = [
    "out"
    "dev"
    "bin"
    # "man"
  ];
  setOutputFlags = false; # Don't let stdenv add --bindir/--libdir flags

  nativeBuildInputs = [ perl ];
  buildInputs = lib.optional (!isStatic) zlib;

  postPatch = ''
    patchShebangs Configure config
  '';

  configurePlatforms = [ ];
  dontAddStaticConfigureFlags = true;
  configureScript = "./config";

  # The older port uses runtime forwarders into ordinary assembly. They cover
  # the x86_64 assembly only, so aarch64 builds the C implementations.
  configureFlags =
    (
      if isStatic then
        [
          "no-asm"
          "no-shared"
          "no-module"
          "no-afalgeng"
          "no-ct"
          "enable-ec_nistp_64_gcc_128"
        ]
      else
        lib.optional (
          !withSafeAssembly && !stdenv.hostPlatform.isAarch64
        ) "-yolo-assembler"
        ++ lib.optional stdenv.hostPlatform.isAarch64 "no-asm"
        ++ [
          "shared"
          "zlib"
        ]
    )
    ++ [
      "--prefix=${placeholder "out"}"
      "--openssldir=etc/ssl"
      "--libdir=lib"
    ]
    ++ lib.optionals (!isStatic) [
      "--with-zlib-lib=${zlib}/lib"
      "--with-zlib-include=${zlib}/include"
    ];

  # makeFlags = [
  #   "MANDIR=$(man)/share/man"
  #   "MANSUFFIX=ssl"
  # ];

  enableParallelBuilding = true;

  doCheck = true;
  preCheck = "patchShebangs util test";
  checkTarget = "test";
  checkFlags = [ "TESTS=test_secmem" ];

  # skip man pages, takes a long time and you already have them
  installTargets = [
    "install_sw"
    "install_ssldirs"
  ];

  postInstall = ''
    mkdir -p $bin
    mv $out/bin $bin/bin

    mkdir -p $dev
    mv $out/include $dev/

    rm -rf $out/etc/ssl/misc
    rmdir $out/etc/ssl/{certs,private}
    # OPENSSLDIR is this store path. Its default CA file is the system's,
    # as Nixpkgs' use-etc-ssl-certs.patch makes it; a relocated tree such
    # as optfil puts its own bundle here instead.
    ln -s /etc/ssl/certs/ca-certificates.crt $out/etc/ssl/cert.pem
    rm -rf $dev/lib/cmake
  '';

  meta = with lib; {
    description = "Cryptographic library (SSL/TLS) - Fil-C build";
    homepage = "https://www.openssl.org/";
    license = licenses.asl20;
    mainProgram = "openssl";
    platforms = platforms.unix;
  };
}
