(** This module extracts the Rocq-proved x86-64 SFI verifier
    [AnfSfiValid.sfi_valid] and its diagnostic entry points to OCaml for
    the standalone `anf-sfi-verify` command-line checker. *)

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNativeString
  ExtrOcamlZBigInt ExtrOcamlNatInt.
From Stdlib Require Import ZArith List.
From Anf Require Import AnfSfi AnfSfiValid.

Extract Constant Z.to_nat =>
  "(fun z -> if Big_int_Z.sign_big_int z <= 0 then 0 else Big_int_Z.int_of_big_int z)".
Extract Constant Z.of_nat => "Big_int_Z.big_int_of_int".
Extract Inlined Constant length => "List.length".
Extract Inlined Constant rev => "List.rev".

Set Extraction Output Directory "extraction".
Extraction "anf_sfi.ml" sfi_valid check_func check_table infer_func check_ins.
