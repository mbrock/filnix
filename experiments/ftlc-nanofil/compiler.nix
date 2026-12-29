# FTLC builds a second compiler with a different C frontend and runtime headers.
# The ordinary compiler keeps its own headers and native code generator.
{
  lib,
  coreutils,
  ftlc,
  filcc-staging,
  backend ? null,
}:
let
  direct = backend == null;
  name = if direct then "ftlc-filc" else "ftlc-nanofil";
in
ftlc.overrideAttrs {
  pname = name;
  patches = [ ./frontend.patch ];
  # FTLC emits a static ELF with no section headers.
  dontPatchELF = true;
  dontStrip = true;
  preBuild = ''
    export FTLC_NOCACHE=1
    CXX=${ftlc}/bin/ftlc
    cp ${./filc.h} src/driver/filc.h
    cp ${if direct then ./direct.cpp else ./nanofil.cpp} src/driver/filc.cpp
  '';
  postInstall = ''
    mkdir -p "$out/libexec"
    mv "$out/bin/ftlc" "$out/libexec/ftlc-ir"
    substitute ${./driver.sh} "$out/bin/${name}" \
      --replace-fail @coreutils@ ${coreutils} \
      --replace-fail @version@ ${ftlc.version} \
      --replace-fail @frontend@ "$out/libexec/ftlc-ir" \
      --replace-fail @backend@ "${if direct then "" else backend}" \
      --replace-fail @filcc@ ${filcc-staging}/bin
    chmod +x "$out/bin/${name}"
  '';
  doInstallCheck = true;
  installCheckPhase = ''
    export PATH="$out/bin:${filcc-staging}/bin:$PATH"
    bash ${./test.sh} ${name} ${./functions.c} ${./caller.c} ${./demo.c} \
      ${lib.optionalString direct "${./globals.c} ${./globals-caller.c} ${./callbacks.c} ${./callbacks-caller.c} ${./varargs.c} ${./varargs-caller.c}"}
  '';
  meta = ftlc.meta // {
    description = "Experimental FTLC compiler for the staging Fil-C ABI";
    mainProgram = name;
  };
}
