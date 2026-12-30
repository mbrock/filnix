# Moppe on plain FTLC

On x86-64 Linux, `nix build .#ftlc-moppe` builds two test programs and
Moppe's NHAL Vulkan demo. The build runs the tests and captures a frame on
Mesa's software Vulkan driver. To repeat the capture with your Vulkan driver:

```sh
./result/bin/moppe-runtime-tests
./result/bin/moppe-math-tests
./result/bin/nhal-demo --frames 1 --capture frame.tga
```

The experiment pins Moppe at `99ec0aa` and disables runtime tracing. It
patches mp-units and gives three-component float vectors a fourth padding
lane. The compiler changes apply only to `ftlc-moppe.compiler`. It uses
the ELF writer from `ftlc-ptr` without enabling pointer instrumentation.

## How the demo calls Vulkan

FTLC normally links its own executable. Here `--native-object` emits one
relocatable object for the demo's C++ sources and leaves external calls for
the system linker. The host C compiler links it with startup code, SDL3 and
the Vulkan loader. This lets the demo call shared libraries directly without
adding a dynamic linker to FTLC.

FTLC uses numeric IDs for indirect calls, whereas Vulkan returns native
addresses. `push.c` makes the one indirect call the capture needs. The
patch disables optional debug utilities and presentation timing. The build
does not test window presentation or hardware ray tracing.

## What still blocks the game

Compiling `moppe/game/game.cc` stops in the terrain headers. FTLC rejects
the frame projection in `torus.hh` and cannot evaluate the quantity arguments
to `spatial::get` in `drainage.hh`. Reduce those cases to compiler tests
before changing more of mp-units. Removing the constraints would hide errors
in conversions between coordinate systems.

Keep the host linker for the Linux game. To remove the C bridge, FTLC needs
to call native addresses and expose callable entry points for callbacks
passed to libraries. Test both directions before restoring the optional
extensions. A Metal port would also need a macOS object format and ABI.
