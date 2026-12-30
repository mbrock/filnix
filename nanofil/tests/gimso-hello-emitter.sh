#!/usr/bin/env bash
# Link the printer against the extraction from the same tree as the proofs.
set -eu
extraction=$1/backend/extraction
sed '/^let report =/,$d' "$extraction/main.ml" >emit.ml
cat >>emit.ml <<'EOF'
let () =
  let read = reader (In_channel.input_all stdin) in
  let md = Option.get (decode_module (Option.get (read ()))) in
  if read () <> None then failwith "expected one checked module";
  List.iter (fun piece -> List.iter (fun lines ->
    if List.exists is_todo lines then failwith "incomplete listing";
    List.iter print_string (rev_lines_parts (List.rev lines) []))
    (Option.get (piece ()))) (module_code_allocated md)
EOF
ocamlfind ocamlopt -package zarith -linkpkg -I "$extraction" "$extraction/nanofil_backend.cmx" emit.ml -o "$2"
