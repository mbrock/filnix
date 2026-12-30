(** This file extracts the Gallina backend to OCaml.
    The driver compares compiler passes with their Prolog
    counterparts, or compiles a module directly from IR text.

    The comparison commands read assembly, ABI plans and module
    terms. They also check the NFB transport and the results of
    pizlonation, promotion and copy propagation.

    The ordinary compiler prints a module one piece at a time.
    The optional assembly checker waits until every function
    passes. A refusal can point to an instruction in the
    final IR through the same source map that the driver prints.

    Integers become zarith's, strings OCaml's and [nat] OCaml's
    `int`, as in the model's extraction. The order of two atoms'
    names becomes OCaml's comparison of strings, which is by byte;
    for UTF-8 that is the order of the character codes. *)

From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNativeString
  ExtrOcamlZBigInt ExtrOcamlNatInt.
From Stdlib Require Import ZArith.
From Nanofil Require Import Term Maps Transport.
From Backend Require Import Text Asm AsmTerm Order Abi PlanTerm Layout Emit EmitData EmitThunk
  EmitModule Regs Nfb Pizlonate HalfCheck CheckReuse CheckRenew CheckGuard CheckHoist Schedule Checks Promote Copy Compile IrText Encode Elf.
From Backend Require Amd64Asm Amd64StaticUsesReport Amd64AuditReport Amd64AuditContractReport
  Amd64CursorReport Amd64CursorWitnesses Amd64AllocCursorDetails Amd64AllocCursorReport
  Amd64CallReport Amd64FipStride Amd64GetterLayout Amd64WordReport.

(** The hash that picks a name's bucket becomes OCaml's string hash,
    as in the model's extraction (theories/core/Extract.v): a lookup
    compares the names in the bucket, so the hash decides no answer,
    and the Gallina one took a fifth of the time of SQLite's plans. *)
Extract Constant Maps.string_hash =>
  "(fun s h -> Big_int_Z.big_int_of_int
     ((Hashtbl.hash s + 31 * Big_int_Z.int_of_big_int h) land 0xFFFFF))".

Extract Inlined Constant atom_compare =>
  "(fun a b -> let c = Stdlib.compare (a : string) b in if c < 0 then Lt else if c = 0 then Eq else Gt)".

(** A [nat] is OCaml's `int`, so the conversions between [nat] and
    [Z] are zarith's: the stdlib's count one by one. *)
Extract Constant Z.to_nat =>
  "(fun z -> if Big_int_Z.sign_big_int z <= 0 then 0 else Big_int_Z.int_of_big_int z)".
Extract Constant Z.of_nat => "Big_int_Z.big_int_of_int".

(** A list's length is OCaml's, which is tail-recursive: the extracted
    [length] is not, and NFB's reader takes the length of SQLite's 4.5
    million words. *)
Extract Inlined Constant length => "List.length".

(** The IR text reader (IrText.v) takes the file's bytes as lists
    of characters. A character's code and the character of a code are
    OCaml's, and a string is filled from its characters, last first,
    in one pass. *)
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
Extraction "nanofil_backend.ml" dline rev_lines_parts
  decode_module module_symbols lower_function lower_thunks plan_term thunks_term term_eqb
  Nfb.encode Nfb.decode Nfb.decode_input enc_module pizlonate_module half_checks_term half_refines_term
  reuse_checks_term reuse_refines_term renew_checks_term renew_refines_term
  guard_checks_term guard_refines_term hoist_checks_term hoist_refines_term
  schedule_checks_term schedule_refines_term checks_term checks_refines_term promote_module copy_module
  compile compile_promoted compile_allocated read_text
  function_lines data_lines alias_lines thunk_lines end_lines module_pieces module_lines is_todo first_todo
  encode_lines dump_parts so_image
  Amd64AuditReport.compile_report Amd64WordReport.report_words
  Amd64AllocCursorReport.compile_alloc_contracts Amd64AllocCursorDetails.compile_alloc_details
  Amd64CallReport.report_calls Amd64FipStride.required_stride Amd64CallReport.report_getter
  Amd64GetterLayout.local_object Amd64GetterLayout.local_cache Amd64GetterLayout.local_getter
  Amd64CursorReport.compile_cursor_report_with_sites Amd64CursorWitnesses.report_witnesses
  Amd64AuditPointerCompiler.pointer_offsets Amd64AuditIncomingCompiler.argument_offsets
  Amd64AuditClaims.claim_rect
  Amd64Asm.register_rows Amd64StaticUsesReport.proof_map.
