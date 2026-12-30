{ ports, ... }:
with ports;
[
  # Use the interpreter's stdio loop instead of FTLC's native history API.
  (addMakeFlag "HAVE_READLINE=no")
  (use (old: {
    # A bytecode operand must carry the entire pointer and its shadow.
    postPatch = (old.postPatch or "") + ''
      substituteInPlace jsi.h --replace-fail 'typedef unsigned short js_Instruction;' 'typedef unsigned long js_Instruction;'
      sed -i '/^#define N (sizeof(num)/,/^#undef N/c\        emit(J, F, OP_NUMBER); emitarg(J, F, 0); memcpy(F->code + F->codelen - 1, \&num, sizeof num);' jscompile.c
      sed -i '/^#define N (sizeof(str)/,/^#undef N/c\    emit(J, F, opcode); emitarg(J, F, 0); memcpy(F->code + F->codelen - 1, \&str, sizeof str);' jscompile.c
    '';
    propagatedBuildInputs = [ ];
    installFlags = [ "install-static" ];
  }))
]
