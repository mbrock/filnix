# Build the λANF lowering (AnfLower.v / AnfNative.v), its driver ./anf-lower,
# and the Rocq-proved x86-64 SFI verifier ./anf-sfi-verify.
#   make            compile, extract, link ./anf-lower
#   make sfi        build the proofs, both verifiers and the OCaml library
#   make clean
# Needs rocq, the Rocq stdlib, ocamlfind and zarith, as the Gallina
# backend does (rocq/backend/Makefile, whose files it imports).
BACKEND = ../../rocq/backend
FLAGS = -R ../../rocq/theories Nanofil -R $(BACKEND) Backend -R . Anf

all: anf-lower

sfi: anf-sfi-verify anf-sfi-verify-elf sfi-lib AnfSfiSound.vo AnfSfiEncodeSound.vo AnfSfiByteExec.vo AnfSfiElfSound.vo SfiIrTest.vo

backend:
	$(MAKE) -C $(BACKEND) Text.vo Order.vo IrText.vo Asm.vo Encode.vo Elf.vo Amd64Word.vo Amd64Memory.vo Amd64Machine.vo Amd64Step.vo ../theories/core/Maps.vo

AnfLower.vo: AnfLower.v backend
	rocq compile $(FLAGS) AnfLower.v

SfiIr.vo: SfiIr.v backend
	rocq compile $(FLAGS) SfiIr.v

SfiEmit.vo: SfiEmit.v SfiIr.vo backend
	rocq compile $(FLAGS) SfiEmit.v

WasmEncode.vo: WasmEncode.v
	rocq compile $(FLAGS) WasmEncode.v

SfiWasm.vo: SfiWasm.v SfiIr.vo WasmEncode.vo backend
	rocq compile $(FLAGS) SfiWasm.v

AnfNative.vo: AnfNative.v AnfLower.vo SfiIr.vo SfiEmit.vo
	rocq compile $(FLAGS) AnfNative.v

AnfSfi.vo: AnfSfi.v backend
	rocq compile $(FLAGS) AnfSfi.v

AnfSfiValid.vo: AnfSfiValid.v AnfSfi.vo
	rocq compile $(FLAGS) AnfSfiValid.v

AnfSfiDecode.vo: AnfSfiDecode.v AnfSfi.vo AnfSfiValid.vo
	rocq compile $(FLAGS) AnfSfiDecode.v

AnfSfiDisasm.vo: AnfSfiDisasm.v AnfSfi.vo
	rocq compile $(FLAGS) AnfSfiDisasm.v

AnfSfiElfVerify.vo: AnfSfiElfVerify.v AnfSfi.vo AnfSfiValid.vo AnfSfiDecode.vo AnfSfiDisasm.vo
	rocq compile $(FLAGS) AnfSfiElfVerify.v

AnfSfiElfExtract.vo: AnfSfiElfExtract.v AnfSfiElfVerify.vo SfiEmit.vo
	mkdir -p extraction
	rocq compile $(FLAGS) AnfSfiElfExtract.v

anf-sfi-verify-elf: AnfSfiElfExtract.vo sfi_verify_elf_main.ml
	cd extraction && ocamlfind ocamlopt -w -a -package zarith,unix -linkpkg \
	  anf_sfi_elf.mli anf_sfi_elf.ml ../sfi_verify_elf_main.ml -o ../anf-sfi-verify-elf

sfi-lib: AnfSfiElfExtract.vo nanofil_sfi.mli nanofil_sfi.ml
	cp nanofil_sfi.mli nanofil_sfi.ml extraction/
	cd extraction && ocamlfind ocamlc -w -a -package zarith -c \
	  nanofil_sfi_core.mli nanofil_sfi_core.ml nanofil_sfi.mli nanofil_sfi.ml
	cd extraction && ocamlc -a -o nanofil_sfi.cma nanofil_sfi_core.cmo nanofil_sfi.cmo
	cd extraction && ocamlfind ocamlopt -w -a -package zarith -c nanofil_sfi_core.ml nanofil_sfi.ml
	cd extraction && ocamlopt -a -o nanofil_sfi.cmxa nanofil_sfi_core.cmx nanofil_sfi.cmx

AnfExtract.vo: AnfExtract.v AnfLower.vo AnfNative.vo AnfSfiDecode.vo SfiWasm.vo
	mkdir -p extraction
	rocq compile $(FLAGS) AnfExtract.v

anf-lower: AnfExtract.vo main.ml
	cd extraction && ocamlfind ocamlopt -w -a -package zarith -linkpkg \
	  anf_lower.mli anf_lower.ml ../main.ml -o ../anf-lower

AnfSfiSound.vo: AnfSfiSound.v AnfSfi.vo AnfSfiValid.vo
	rocq compile $(FLAGS) AnfSfiSound.v

AnfSfiEncodeSound.vo: AnfSfiEncodeSound.v AnfSfi.vo AnfSfiDisasm.vo backend
	rocq compile $(FLAGS) AnfSfiEncodeSound.v

AnfSfiByteExec.vo: AnfSfiByteExec.v AnfSfi.vo AnfSfiValid.vo AnfSfiSound.vo AnfSfiDisasm.vo AnfSfiEncodeSound.vo
	rocq compile $(FLAGS) AnfSfiByteExec.v

AnfSfiElfSound.vo: AnfSfiElfSound.v AnfSfi.vo AnfSfiValid.vo AnfSfiSound.vo AnfSfiDisasm.vo AnfSfiEncodeSound.vo AnfSfiElfVerify.vo AnfSfiByteExec.vo
	rocq compile $(FLAGS) AnfSfiElfSound.v

SfiIrTest.vo: SfiIrTest.v SfiIr.vo SfiEmit.vo SfiWasm.vo AnfSfi.vo AnfSfiValid.vo AnfSfiDecode.vo AnfSfiElfVerify.vo
	rocq compile $(FLAGS) SfiIrTest.v

AnfSfiExtract.vo: AnfSfiExtract.v AnfSfi.vo AnfSfiValid.vo
	mkdir -p extraction
	rocq compile $(FLAGS) AnfSfiExtract.v

anf-sfi-verify: AnfSfiExtract.vo sfi_verify_main.ml
	cd extraction && ocamlfind ocamlopt -w -a -package zarith,unix -linkpkg \
	  anf_sfi.mli anf_sfi.ml ../sfi_verify_main.ml -o ../anf-sfi-verify

clean:
	rm -rf *.vo *.vok *.vos *.glob .*.aux anf-lower anf-sfi-verify anf-sfi-verify-elf extraction

.PHONY: all sfi sfi-lib backend clean
