{ ports, ... }:
with ports;
[
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # FTLC cannot compile the Microsoft ABI backend. Reject those CIFs.
      substituteInPlace src/x86/ffi64.c --replace-fail 'return ffi_prep_cif_machdep_efi64(cif);' 'return FFI_BAD_ABI;'
    '';
  }))
]
