module Word = Z
include Nanofil_sfi_core

let verify_elf image =
  let length = Word.of_int (String.length image) in
  let byte i = Word.of_int (Char.code image.[Word.to_int i]) in
  match verify_sfi_elf length byte with
  | ElfOk info -> Ok info
  | ElfErr why -> Error why

let compile m =
  (* The extracted emitter recurses on a nat represented as an OCaml int.
     Check the ABI range before asking it to build the dispatch stubs. *)
  if List.exists (fun t -> t.sit_arity < 1 || t.sit_arity > 16) m.sim_tables then
    Error "SFI dispatch table arity must be between 1 and 16"
  else
    match verify_and_encode_so (emit_sfi_module_lines m) with
    | Inr why -> Error why
    | Inl bytes ->
        let buf = Buffer.create (List.length bytes) in
        List.iter (fun b -> Buffer.add_char buf (Char.chr (Word.to_int b))) bytes;
        let image = Buffer.contents buf in
        Result.map (fun info -> image, info) (verify_elf image)
