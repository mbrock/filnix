(** Extraction of the λANF lowering (AnfLower.v) and of IrText.v's
    reader to OCaml, for the driver main.ml. The constants are
    extracted as the backend's extraction (rocq/backend/Extract.v)
    extracts them. *)

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNativeString
  ExtrOcamlZBigInt ExtrOcamlNatInt.
From Stdlib Require Import ZArith List.
From Nanofil Require Import Term Maps.
From Backend Require Import IrText.
From Anf Require Import AnfLower AnfNative AnfSfiDecode SfiWasm.

Definition lower_wasm (cs : list term) : res (list Z * counts) :=
  match lower_anf_to_sfi_ir_with false cs with
  | Err e => Err e
  | Ok (m, cnts) => Ok (emit_sfi_wasm m, cnts)
  end.

Extract Constant Maps.string_hash =>
  "(fun s h -> Big_int_Z.big_int_of_int
     ((Hashtbl.hash s + 31 * Big_int_Z.int_of_big_int h) land 0xFFFFF))".
Extract Constant Z.to_nat =>
  "(fun z -> if Big_int_Z.sign_big_int z <= 0 then 0 else Big_int_Z.int_of_big_int z)".
Extract Constant Z.of_nat => "Big_int_Z.big_int_of_int".
Extract Inlined Constant length => "List.length".
Extract Inlined Constant rev => "List.rev".
Extract Constant IrText.code => "Char.code".
Extract Constant IrText.byte => "Char.chr".
Extract Constant IrText.string_of_rev =>
  "(fun cs ->
     let n = List.length cs in
     let b = Bytes.create n in
     let rec fill i = function
       | [] -> ()
       | c :: r -> Bytes.unsafe_set b i c; fill (i - 1) r in
     fill (n - 1) cs;
     Bytes.unsafe_to_string b)".

Set Extraction Output Directory "extraction".
Extraction "anf_lower.ml" lower lower_native lower_native_lines lower_wasm verify_and_encode_so text_clauses.
