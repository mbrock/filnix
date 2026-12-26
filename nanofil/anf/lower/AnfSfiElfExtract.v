(** The command-line verifier and the OCaml library both check the final
    ELF image with [AnfSfiElfVerify.verify_sfi_elf]. We extract the verifier
    separately for the Fil-C entry door so it need not link the emitter
    or the assembler. *)

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNativeString
  ExtrOcamlZBigInt ExtrOcamlNatInt.
From Stdlib Require Import ZArith List.
From Nanofil Require Import Maps.
From Anf Require Import AnfSfi AnfSfiValid AnfSfiDisasm AnfSfiElfVerify.

Extract Constant Maps.string_hash =>
  "(fun s h -> Big_int_Z.big_int_of_int
     ((Hashtbl.hash s + 31 * Big_int_Z.int_of_big_int h) land 0xFFFFF))".
Extract Constant Z.to_nat =>
  "(fun z -> if Big_int_Z.sign_big_int z <= 0 then 0 else Big_int_Z.int_of_big_int z)".
Extract Constant Z.of_nat => "Big_int_Z.big_int_of_int".
Extract Constant Z.land => "Z.logand".
Extract Constant Z.lor => "Z.logor".
Extract Constant Z.lxor => "Z.logxor".
Extract Constant Z.shiftr =>
  "(fun x n -> let s = Z.sign n in if s = 0 then x else if s > 0 then Z.shift_right x (Z.to_int n) else Z.shift_left x (Z.to_int (Z.neg n)))".
Extract Constant Z.shiftl =>
  "(fun x n -> let s = Z.sign n in if s = 0 then x else if s > 0 then Z.shift_left x (Z.to_int n) else Z.shift_right x (Z.to_int (Z.neg n)))".
Extract Inlined Constant length => "List.length".
Extract Inlined Constant rev => "List.rev".

Set Extraction Output Directory "extraction".
Extraction "anf_sfi_elf.ml" verify_sfi_elf.

From Anf Require Import SfiEmit AnfSfiDecode.
Extraction "nanofil_sfi_core.ml" emit_sfi_module_lines verify_and_encode_so verify_sfi_elf.
