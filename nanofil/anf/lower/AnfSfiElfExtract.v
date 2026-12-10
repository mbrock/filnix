(** This module extracts the pure Rocq ELF64 + x86-64 machine-code
    verifier [AnfSfiElfVerify.verify_sfi_elf] to OCaml for the
    `anf-sfi-verify-elf` command-line verifier and Fil-C door admission
    check. *)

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
Extract Inlined Constant length => "List.length".
Extract Inlined Constant rev => "List.rev".

Set Extraction Output Directory "extraction".
Extraction "anf_sfi_elf.ml" verify_sfi_elf.
