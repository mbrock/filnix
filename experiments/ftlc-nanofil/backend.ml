(* FTLC has already parsed the C. Use the extracted C compilation entry
   point: the standalone IR command rejects modules without pointers. *)
open Nanofil_backend

let fail message = prerr_endline ("ftlc-nanofil: " ^ message); exit 1

let rec show = function
  | TInt n -> print_string (Big_int_Z.string_of_big_int n)
  | TAtom a when a = "" || a.[0] < 'a' || a.[0] > 'z' -> Printf.printf "'%s'" a
  | TAtom a -> print_string a
  | TList xs -> print_string "["; args xs; print_string "]"
  | TApp (f, xs) -> print_string f; print_string "("; args xs; print_string ")"
and args xs = List.iteri (fun i x -> if i > 0 then print_string ","; show x) xs

let assembly piece =
  match piece () with
  | None -> fail "no emission plan"
  | Some groups -> List.iter (fun lines ->
      match first_todo lines with
      | Some why -> fail why
      | None -> List.iter print_string (rev_lines_parts (List.rev lines) [])) groups

let () =
  let bytes = In_channel.input_all stdin in
  let input = TextPiece (List.of_seq (String.to_seq bytes), fun () -> TextEnd) in
  match read_text input with
  | None -> fail "cannot read FTLC output"
  | Some m ->
    match cc_checks CMReference false m with
    | Refused why | Outside why -> fail why
    | Pieces _ when Sys.argv.(1) = "checked" ->
      (match pizlonate_module m with
       | Some (TApp ("module", [TList items])) ->
           List.iter (fun item -> show item; print_endline ".") items
       | _ -> fail "cannot print checked module")
    | Pieces ps -> List.iter assembly ps
