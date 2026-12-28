(* The driver of the extracted backend: the gates of its parts.

   With no argument it is the printer's: it reads the line terms
   `nanofil asm-terms FILE TEXT` prints from stdin, decodes each
   (AsmTerm.v's dline) and writes their text (Asm.v's
   rev_lines_parts) to stdout, which tests/asm.sh compares with the
   text that command wrote. It exits 1 on a term that is not a line.

   With `abi` it is the ABI plans' (see [abi] below), and with
   `emit` the emission's (see [emit]). With `compile FILE.ir` it is
   the standalone compiler (see [compile_file]), which reads no
   terms, and with `compile-promoted FILE.ir` that compiler after
   promotion and copy propagation, with selected branches.

   The terms are SWI-Prolog's write_canonical form (format's ~k):
   integers, atoms (bare or quoted), compounds f(A, ...) and proper
   lists [A, ...], each top-level term ended by a full stop. The
   parser is the model driver's (rocq/extraction/main.ml), over this
   extraction's copy of the term type. *)

open Nanofil_backend

exception Syntax of string

(* [reader s] reads the next term of [s] at each call, and None at
   its end. *)
let reader (s : string) : unit -> term option =
  let n = String.length s in
  let pos = ref 0 in
  let peek () = if !pos < n then s.[!pos] else '\000' in
  let rec skip () =
    if !pos < n then
      match s.[!pos] with
      | ' ' | '\n' | '\t' | '\r' -> incr pos; skip ()
      | '%' -> while !pos < n && s.[!pos] <> '\n' do incr pos done; skip ()
      | _ -> ()
  in
  let expect c =
    skip ();
    if peek () = c then incr pos
    else raise (Syntax (Printf.sprintf "expected %c at %d" c !pos))
  in
  let is_alnum c =
    (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c >= '\128'
  in
  let is_digit c = c >= '0' && c <= '9' in
  let is_symbol c = String.contains "+-*/\\^<>=~:.?@#&$;!" c in
  let quoted () =
    (* after the opening quote *)
    let b = Buffer.create 16 in
    let rec go () =
      if !pos >= n then raise (Syntax "unterminated quoted atom");
      let c = s.[!pos] in
      incr pos;
      if c = '\'' then
        if peek () = '\'' then (incr pos; Buffer.add_char b '\''; go ()) else ()
      else if c = '\\' then begin
        let e = s.[!pos] in
        incr pos;
        (match e with
         | 'n' -> Buffer.add_char b '\n'
         | 't' -> Buffer.add_char b '\t'
         | 'r' -> Buffer.add_char b '\r'
         | 'a' -> Buffer.add_char b '\007'
         | 'b' -> Buffer.add_char b '\b'
         | 'f' -> Buffer.add_char b '\012'
         | 'v' -> Buffer.add_char b '\011'
         | '0' .. '7' ->
             let st = !pos - 1 in
             while s.[!pos] <> '\\' do incr pos done;
             let code = int_of_string ("0o" ^ String.sub s st (!pos - st)) in
             incr pos; Buffer.add_char b (Char.chr code)
         | 'x' ->
             let st = !pos in
             while s.[!pos] <> '\\' do incr pos done;
             let code = int_of_string ("0x" ^ String.sub s st (!pos - st)) in
             incr pos;
             if code < 128 then Buffer.add_char b (Char.chr code)
             else Buffer.add_utf_8_uchar b (Uchar.of_int code)
         | '\n' -> ()
         | c -> Buffer.add_char b c);
        go ()
      end else (Buffer.add_char b c; go ())
    in
    go (); Buffer.contents b
  in
  let rec term () : term =
    skip ();
    let c = peek () in
    if c = '[' then begin
      incr pos; skip ();
      if peek () = ']' then (incr pos; TList [])
      else begin
        let items = args () in
        expect ']'; TList items
      end
    end else if is_digit c || (c = '-' && !pos + 1 < n && is_digit s.[!pos + 1]) then begin
      let st = !pos in
      incr pos;
      while !pos < n && is_digit s.[!pos] do incr pos done;
      TInt (Big_int_Z.big_int_of_string (String.sub s st (!pos - st)))
    end else begin
      let name =
        if c = '\'' then (incr pos; quoted ())
        else if is_alnum c then begin
          let st = !pos in
          while !pos < n && is_alnum s.[!pos] do incr pos done;
          String.sub s st (!pos - st)
        end else if is_symbol c then begin
          let st = !pos in
          while !pos < n && is_symbol s.[!pos] do incr pos done;
          String.sub s st (!pos - st)
        end else if c = '{' && !pos + 1 < n && s.[!pos + 1] = '}' then (pos := !pos + 2; "{}")
        else raise (Syntax (Printf.sprintf "unexpected %C at %d" c !pos))
      in
      if peek () = '(' then begin
        incr pos;
        let xs = args () in
        expect ')'; TApp (name, xs)
      end else TAtom name
    end
  and args () =
    let t = term () in
    skip ();
    if peek () = ',' then (incr pos; t :: args ()) else [t]
  in
  fun () ->
    skip ();
    if !pos >= n then None
    else begin
      let t = term () in
      expect '.';
      Some t
    end

(* NANOFIL_BACKEND_TIME=1 reports the CPU seconds of each step on
   stderr, for the campaign's timings. *)
let report = Sys.getenv_opt "NANOFIL_BACKEND_TIME" <> None
let parse_s = ref 0.0 and decode_s = ref 0.0 and print_s = ref 0.0 and lower_s = ref 0.0

let timed total f =
  if report then begin
    let t0 = Sys.time () in
    let x = f () in
    total := !total +. (Sys.time () -. t0);
    x
  end else f ()

(* The terms are read, decoded and printed a chunk of lines at a
   time, so nothing of a whole module (SQLite has 5.5 million lines
   and 135 MB of text) is held but the input. A chunk is small
   enough for its terms, lines and parts to die in the minor heap:
   with 4096 lines they were promoted first, and SQLite took twice
   as long. *)
let chunk = 64

let asm () =
  let next = reader (In_channel.input_all stdin) in
  set_binary_mode_out stdout true;
  let count = ref 0 in
  let text = Buffer.create 65536 in
  let rec terms acc k =
    if k = chunk then acc
    else match next () with
      | Some t -> terms (t :: acc) (k + 1)
      | None -> acc
  in
  (* The lines of the terms [rev], which are in reverse, in order. *)
  let lines rev =
    let i = ref (!count + List.length rev + 1) in
    List.rev_map (fun t ->
        decr i;
        match dline t with
        | Some l -> l
        | None ->
            Printf.eprintf "nanofil-backend: term %d is not a line\n" !i;
            exit 1)
      rev
  in
  let rec go () =
    match timed parse_s (fun () -> terms [] 0) with
    | [] -> ()
    | rev ->
        let ls = timed decode_s (fun () -> lines rev) in
        count := !count + List.length rev;
        (* The printer reads the lines in reverse. *)
        timed print_s (fun () ->
          List.iter (Buffer.add_string text) (rev_lines_parts (List.rev ls) []);
          Buffer.output_buffer stdout text;
          Buffer.clear text);
        go ()
  in
  go ();
  if report then
    Printf.eprintf "nanofil-backend: %d lines parse %.3fs decode %.3fs print %.3fs\n"
      !count !parse_s !decode_s !print_s

(* A term as Prolog writes it, quotes aside: for reporting. *)
let rec show b = function
  | TInt n -> Buffer.add_string b (Big_int_Z.string_of_big_int n)
  | TAtom a -> Buffer.add_string b a
  | TList ts -> Buffer.add_char b '['; show_args b ts; Buffer.add_char b ']'
  | TApp (f, ts) ->
      Buffer.add_string b f; Buffer.add_char b '('; show_args b ts; Buffer.add_char b ')'
and show_args b = function
  | [] -> ()
  | [t] -> show b t
  | t :: ts -> show b t; Buffer.add_char b ','; show_args b ts

let shown t =
  let b = Buffer.create 256 in
  show b t;
  if Buffer.length b > 600 then Buffer.sub b 0 600 ^ "..." else Buffer.contents b

(* Where the terms [ours] and [theirs] first differ: the path of
   argument and element numbers to the innermost pair of subterms
   that differ in more than one argument, and that pair. *)
let rec first_difference path ours theirs =
  let here () = (List.rev path, ours, theirs) in
  let inside xs ys =
    if List.length xs <> List.length ys then here ()
    else
      match List.filter (fun (_, (x, y)) -> not (term_eqb x y))
              (List.mapi (fun i p -> (i, p)) (List.combine xs ys)) with
      | [(i, (x, y))] -> first_difference (string_of_int (i + 1) :: path) x y
      | _ -> here ()
  in
  match ours, theirs with
  | TApp (f, xs), TApp (g, ys) when f = g -> inside xs ys
  | TList xs, TList ys -> inside xs ys
  | _ -> here ()

(* The gate of the ABI plans (tests/abi.sh). Stdin is what `nanofil
   abi-terms FILE` prints: the checked module, then an
   `abi_function(...)` for each function, then `thunks(...)`. Each
   plan Abi.v builds for a function of the core subset must be the
   term the Prolog compiler printed. A function the model keeps
   outside the subset is counted and passed over; another of the subset
   that the backend refuses is counted, named on stderr, and fails
   the gate if NANOFIL_BACKEND_STRICT is set. Exits 1 on a plan that
   differs. *)
let abi () =
  let next = reader (In_channel.input_all stdin) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 1) fmt in
  let lower_s = ref 0.0 and compare_s = ref 0.0 in
  let next () = timed parse_s next in
  let md =
    match next () with
    | Some t ->
        (match timed decode_s (fun () -> decode_module t) with
         | Some md -> md
         | None -> fail "the first term is not a module")
    | None -> fail "no module"
  in
  let sy = timed lower_s (fun () -> module_symbols md) in
  let items = Hashtbl.create 64 in
  List.iter (fun it ->
      match it with
      | IFunc f -> if not (Hashtbl.mem items f.fn_name) then Hashtbl.add items f.fn_name it
      | IOutside (n, _) -> if not (Hashtbl.mem items n) then Hashtbl.add items n it
      | _ -> ())
    md;
  let same = ref 0 and differ = ref 0 and refused = ref 0 and outside = ref 0 in
  let compare what ours theirs =
    if timed compare_s (fun () -> term_eqb ours theirs) then incr same
    else begin
      incr differ;
      let path, a, b = first_difference [] ours theirs in
      Printf.eprintf "DIFFER %s at %s\n  rocq:   %s\n  prolog: %s\n" what
        (String.concat "." path) (shown a) (shown b)
    end
  in
  let rec go () =
    match next () with
    | None -> ()
    | Some (TApp ("abi_function", name :: _) as theirs) ->
        (match Hashtbl.find_opt items name with
         | Some (IFunc f) ->
             (match timed lower_s (fun () -> Option.map plan_term (lower_function sy f)) with
              | Some ours -> compare (shown name) ours theirs
              | None -> incr refused; Printf.eprintf "refused %s\n" (shown name))
         | Some _ -> incr outside
         | None -> fail "the module has no function %s" (shown name));
        go ()
    | Some (TApp ("thunks", _) as theirs) ->
        (match timed lower_s (fun () -> Option.map thunks_term (lower_thunks sy md)) with
         | Some ours -> compare "thunks" ours theirs
         | None -> incr refused; prerr_endline "refused thunks");
        go ()
    | Some t -> fail "not a plan: %s" (shown t)
  in
  go ();
  Printf.printf "plans same %d differ %d refused %d outside %d\n" !same !differ !refused !outside;
  if report then
    Printf.eprintf "nanofil-backend: parse %.3fs decode %.3fs lower %.3fs compare %.3fs\n"
      !parse_s !decode_s !lower_s !compare_s;
  if !differ > 0 || (!refused > 0 && Sys.getenv_opt "NANOFIL_BACKEND_STRICT" <> None) then exit 1

(* The gate of the emission (tests/emit.sh). Stdin is what `nanofil
   emit-terms FILE` prints: the checked module, then a list of line
   terms for each item in order, for each weak thunk in order and for
   the end of the file. Each list is held to the lines the backend
   gives the same item or thunk (EmitModule.v), compared as text.
   Where the backend has a todo line, the lines before the first one
   must begin the Prolog compiler's and the lines after the last one
   must end them; such a list is counted as partial, and its first
   todo is tallied on stderr. A function the model keeps outside its
   subset is counted as outside and another the backend builds no
   plan for as refused; both are passed over.
   Exits 1 on a list that
   differs or is missing, or, if NANOFIL_BACKEND_STRICT is set, on
   one that is partial or refused. *)
let emit () =
  let next = reader (In_channel.input_all stdin) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 1) fmt in
  let lower_s = ref 0.0 and emit_s = ref 0.0 and compare_s = ref 0.0 in
  let next () = timed parse_s next in
  let md =
    match next () with
    | Some t ->
        (match timed decode_s (fun () -> decode_module t) with
         | Some md -> md
         | None -> fail "the first term is not a module")
    | None -> fail "no module"
  in
  let sy = timed lower_s (fun () -> module_symbols md) in
  (* same, differ and partial, for functions, data and thunks. *)
  let counts = Array.make_matrix 3 3 0 in
  let refused = ref 0 and outside = ref 0 in
  let todos = Hashtbl.create 16 in
  let text l = String.concat "" (rev_lines_parts [l] []) in
  let list_of what = function
    | Some (TList theirs) -> theirs
    | Some t -> fail "not a list of lines for %s: %s" what (shown t)
    | None -> fail "no lines for %s" what
  in
  let check kind name ours theirs =
    let theirs = Array.of_list (List.map (fun t ->
        match dline t with
        | Some l -> text l
        | None -> fail "not a line: %s" (shown t)) theirs) in
    let ours = Array.of_list ours in
    let n = Array.length ours and m = Array.length theirs in
    let first = ref n and last = ref (-1) in
    Array.iteri (fun i l -> if is_todo l then begin
        if !first = n then first := i; last := i end) ours;
    let ours_text = Array.map text ours in
    (* The lines before the first todo begin theirs. *)
    let bad = ref None in
    (try
       for i = 0 to !first - 1 do
         if i >= m || ours_text.(i) <> theirs.(i) then begin
           bad := Some (i, ours_text.(i), if i < m then theirs.(i) else "(none)\n"); raise Exit end
       done;
       if !first = n then begin
         if n < m then begin bad := Some (n, "(none)\n", theirs.(n)); raise Exit end
       end else
         (* The lines after the last todo end theirs. *)
         for k = 1 to n - 1 - !last do
           if m - k < 0 || ours_text.(n - k) <> theirs.(m - k) then begin
             bad := Some (n - k, ours_text.(n - k), if m - k >= 0 then theirs.(m - k) else "(none)\n");
             raise Exit end
         done
     with Exit -> ());
    match !bad with
    | Some (i, a, b) ->
        counts.(kind).(1) <- counts.(kind).(1) + 1;
        Printf.eprintf "DIFFER %s at line %d\n  rocq:   %s  prolog: %s" name i a b
    | None ->
        if !first = n then counts.(kind).(0) <- counts.(kind).(0) + 1
        else begin
          counts.(kind).(2) <- counts.(kind).(2) + 1;
          let what = match first_todo (Array.to_list ours) with Some w -> w | None -> "" in
          Hashtbl.replace todos what (1 + Option.value ~default:0 (Hashtbl.find_opt todos what))
        end
  in
  let held kind name ours theirs =
    let ours = timed emit_s ours in
    timed compare_s (fun () -> check kind name ours theirs)
  in
  List.iter (fun it ->
      match it with
      | IFunc f ->
          let name = shown f.fn_name in
          let theirs = list_of name (next ()) in
          (match timed lower_s (fun () -> lower_function sy f) with
           | Some p -> held 0 name (fun () -> function_lines p) theirs
           | None -> incr refused; Printf.eprintf "refused %s\n" name)
      | IOutside (n, _) -> ignore (list_of (shown n) (next ())); incr outside
      | IData (n, lk, align, items) ->
          let name = shown n in
          held 1 name (fun () -> data_lines n lk align items) (list_of name (next ()))
      | IAlias (n, lk, target) ->
          let name = shown n in
          held 1 name (fun () -> alias_lines sy n lk target) (list_of name (next ())))
    md;
  (* The thunks, then the end of the file, which is the last list. *)
  let rec rest acc = match next () with None -> List.rev acc | t -> rest (list_of "a thunk" t :: acc) in
  let lists = rest [] in
  let thunks, last =
    match List.rev lists with
    | last :: thunks -> List.rev thunks, last
    | [] -> fail "no lines for the end of the file"
  in
  (match timed lower_s (fun () -> lower_thunks sy md) with
   | Some ts ->
       if List.length ts <> List.length thunks then
         fail "%d thunks, and lines for %d" (List.length ts) (List.length thunks);
       List.iter2 (fun t theirs ->
           held 2 ("the thunk of " ^ shown t.th_name) (fun () -> thunk_lines t) theirs)
         ts thunks
   | None -> incr refused; prerr_endline "refused thunks");
  let ends = counts.(1).(1) in
  check 1 "the end of the file" end_lines last;
  let end_differs = counts.(1).(1) > ends in
  if not end_differs then counts.(1).(0) <- counts.(1).(0) - 1;
  let c = counts in
  Printf.printf
    "functions same %d differ %d partial %d refused %d outside %d, data same %d differ %d partial %d, thunks same %d differ %d partial %d\n"
    c.(0).(0) c.(0).(1) c.(0).(2) !refused !outside
    c.(1).(0) c.(1).(1) c.(1).(2) c.(2).(0) c.(2).(1) c.(2).(2);
  Hashtbl.iter (fun what k -> Printf.eprintf "todo %6d %s\n" k what) todos;
  if report then
    Printf.eprintf "nanofil-backend: parse %.3fs decode %.3fs lower %.3fs emit %.3fs compare %.3fs\n"
      !parse_s !decode_s !lower_s !emit_s !compare_s;
  let sum j = c.(0).(j) + c.(1).(j) + c.(2).(j) in
  if sum 1 > 0
     || ((sum 2 > 0 || !refused > 0) && Sys.getenv_opt "NANOFIL_BACKEND_STRICT" <> None)
  then exit 1

(* Prints the lines of a module's pieces (EmitModule.v's
   module_pieces) as Asm.v prints them. Each piece is printed before
   the next is asked for, so its lines die in the minor heap. Exits
   3, with the output cut short, at a piece that is nothing or has a
   form that is not ported. *)
let print_pieces pieces =
  let pass fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 3) fmt in
  set_binary_mode_out stdout true;
  let text = Buffer.create 65536 in
  (* A chunk of lines at a time, as in asm above. *)
  let rec take k rev = function
    | l :: ls when k > 0 -> take (k - 1) (l :: rev) ls
    | ls -> (rev, ls)
  in
  let rec print = function
    | [] -> ()
    | ls ->
        let rev, rest = take chunk [] ls in
        List.iter (Buffer.add_string text) (rev_lines_parts rev []);
        Buffer.output_buffer stdout text;
        Buffer.clear text;
        print rest
  in
  List.iter (fun piece ->
      match timed lower_s (fun () -> piece ()) with
      | None -> pass "a function is outside the subset or has no plan"
      | Some lists ->
          List.iter (fun ls ->
              (match first_todo ls with
               | Some what -> pass "not ported: %s" what
               | None -> ());
              timed print_s (fun () -> print ls)) lists)
    pieces

(* The assembly of a checked module, the first term of stdin, as
   EmitModule.v's module_pieces gives it and Asm.v prints it: what
   `nanofil compile` prints for the module without -O. Exits 3, with
   its output cut short, for a module the backend does not take
   whole: one with a function outside the subset or without a plan,
   or with a form that is not ported. *)
let whole () =
  let next = reader (In_channel.input_all stdin) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 1) fmt in
  let md =
    match timed parse_s next with
    | Some t ->
        (match timed decode_s (fun () -> decode_module t) with
         | Some md -> md
         | None -> fail "the first term is not a module")
    | None -> fail "no module"
  in
  print_pieces (timed lower_s (fun () -> module_pieces md));
  if report then
    Printf.eprintf "nanofil-backend: parse %.3fs decode %.3fs lower and emit %.3fs print %.3fs\n"
      !parse_s !decode_s !lower_s !print_s

(* The assembly of the unchecked module m, as Compile.v compiles it:
   what `nanofil compile` prints for its IR text without -O. Exits 1
   for a module that is not valid, and 3, as `module` above, for one
   the backend does not take. *)
let compile_term ?(mode = `Plain) m =
  let check_s = ref 0.0 in
  let run () =
    match mode with
    | `Plain -> compile m
    | `Promoted -> compile_promoted m
    | `Allocated checks -> compile_allocated_checks checks m
  in
  (match timed check_s run with
   | Refused why -> prerr_endline ("nanofil-backend: " ^ why); exit 1
   | Outside why -> prerr_endline ("nanofil-backend: " ^ why); exit 3
   | Pieces ps -> print_pieces ps);
  if report then
    Printf.eprintf
      "nanofil-backend: read %.3fs pizlonate and validate %.3fs lower and emit %.3fs print %.3fs\n"
      !parse_s !check_s !lower_s !print_s

(* compile_term of the first term of stdin, which is what `nanofil
   read-terms FILE.ir` prints. *)
let compile_terms () =
  match timed parse_s (reader (In_channel.input_all stdin)) with
  | Some m -> compile_term m
  | None -> prerr_endline "nanofil-backend: no module"; exit 1

(* The bytes of the file f as the text IrText.v reads: pieces of
   NANOFIL_BACKEND_PIECE bytes (default 1 MB), each a list of
   characters made when the reader asks for it, so the whole file is
   never a list. *)
let file_text ?(dash_stdin = false) f =
  let size = match Sys.getenv_opt "NANOFIL_BACKEND_PIECE" with
    | Some n -> int_of_string n
    | None -> 1 lsl 20 in
  let ic = if dash_stdin && f = "-" then stdin else In_channel.open_bin f in
  let buf = Bytes.create size in
  let rec fill at =
    let n = if at < size then In_channel.input ic buf at (size - at) else 0 in
    if n = 0 then at else fill (at + n) in
  let rec next () =
    let n = fill 0 in
    if n = 0 then (if ic != stdin then In_channel.close ic; TextEnd)
    else
      let rec go i acc = if i < 0 then acc else go (i - 1) (Bytes.unsafe_get buf i :: acc) in
      TextPiece (go (n - 1) [], next)
  in
  next ()

(* `compile FILE.ir`: the standalone compiler. IrText.v reads the
   text and Compile.v compiles the module; nothing of Prolog is in
   the path. Exits 1 for a text the reader does not take. *)
let compile_file ?(mode = `Plain) f =
  match timed parse_s (fun () -> read_text (file_text ~dash_stdin:true f)) with
  | Some m -> compile_term ~mode m
  | None -> prerr_endline "nanofil-backend: the IR text is not read"; exit 1

(* Witnesses refer to the complete listing. The older source map uses
   offsets relative to the beginning of each function. *)
let print_witness w =
  let open Audit in
  Printf.sprintf
    ({|{"item":%d,"block":%d,"instruction":%d,"entry":%s,"file_pc":%d,|} ^^
     {|"operand":%s,"input":%s,"displacement":%s,"lower":%s,"width":%s,"need":%s,"alignment":%s}|})
    w.witness_item w.witness_block w.witness_instruction (quote w.witness_entry)
    w.witness_pc (quote (reg w.witness_operand)) (quote (reg w.witness_input))
    (z w.witness_displacement) (quote (reg w.witness_lower)) (z w.witness_width)
    (quote (match w.witness_need with Read -> "read" | Write -> "write"))
    (z w.witness_alignment)

(* The base for this kind of witness is the allocated payload.
   The allocator returns the header in RAX, which can later hold
   the operand. The entry value of RAX plays no role. *)
let print_allocation w =
  let open Audit in
  Printf.sprintf
    ({|{"item":%d,"block":%d,"instruction":%d,"entry":%s,"file_pc":%d,|} ^^
     {|"operand":%s,"allocation_offset":%s,"width":%s,"need":%s,"alignment":%s}|})
    w.site_item w.site_block w.site_instruction (quote w.site_entry)
    w.site_pc (quote (reg w.site_operand)) (z w.site_delta) (z w.site_width)
    (quote (match w.site_need with Read -> "read" | Write -> "write"))
    (z w.site_alignment)

(* The getter check is local to one entry and requires the cache to
   have been initialized. It never authorizes emitting the file. *)
let print_getter data item program =
  let open Audit in
  let d = program.getter_data and proc = program.getter_proc in
  Printf.printf
    ({|{"accepted":true,"scope":"warm-getter","data":%d,"item":%d,"entry":%s,|} ^^
     {|"stack_bytes":%s,"getter":%s,"object":%s,"cache":%s,"readonly":%b}|} ^^ "\n")
    data item (quote proc.entry) (z proc.depth) (quote (local_getter d))
    (quote (local_object d)) (quote (local_cache d)) d.local_readonly

(* Bound the search for facts at joins. The checker validates the
   resulting table independently of the search and the number of passes. *)
let audited_file audit json checks f =
  let rounds = 8 in
  let accept ?contracts ?hinted_items ?allocations ?calls md outputs =
    if json then
      let hints = Option.map (fun sites ->
        let rows = timed lower_s (fun () -> report_witnesses rounds md outputs sites) in
        (sites, List.map print_witness rows)) hinted_items in
      Audit.report ?contracts ?hints ?allocations ?calls md
    else print_pieces (List.map (fun ls () -> Some ls) outputs) in
  match timed parse_s (fun () -> read_text (file_text ~dash_stdin:true f)), audit with
  | None, _ -> Audit.refuse json (CompilerRefused "the IR text is not read")
  | Some m, `Calls ->
      (match timed lower_s (fun () -> report_calls rounds checks m) with
       | Unavailable why -> Audit.refuse json why
       | Unconfirmed -> Audit.fail json
           (4, "direct-calls", "cannot certify all entries under the direct call contract")
       | Confirmed ((md, outputs), file) ->
           let returns_lower = List.filter_map
             (fun p -> if p.gives_lower then Some p.inputs.symbol else None) file.profiles in
           accept ~calls:(required_stride file, returns_lower) md outputs)
  | Some m, `Contracts ->
      let (result, entries), rows = timed lower_s (fun () ->
        if json then compile_alloc_details rounds checks m
        else (compile_alloc_contracts rounds checks m, [])) in
      let allocations = (entries, List.map print_allocation rows) in
      (match result with
       | RejectedContracts why -> Audit.refuse ~allocations json why
       | AcceptedContracts (md, outputs, cs) -> accept ~contracts:cs ~allocations md outputs)
  | Some m, `Hints ->
      let result, sites = timed lower_s (fun () ->
        compile_cursor_report_with_sites rounds checks m) in
      (match result with
       | RejectedAssembly why -> Audit.refuse json why
       | AcceptedAssembly (md, outputs) -> accept ~hinted_items:sites md outputs)
  | Some m, `Getter (data, item) ->
      (match timed lower_s (fun () -> report_getter rounds checks m data item) with
       | Unavailable why -> Audit.refuse true why
       | Unconfirmed -> Audit.fail true
           (4, "warm-getter", "cannot certify this entry with the selected global")
       | Confirmed program -> print_getter data item program)
  | Some m, `Standard ->
      (match timed lower_s (fun () -> compile_report rounds checks m) with
       | RejectedAssembly why -> Audit.refuse json why
       | AcceptedAssembly (md, outputs) -> accept md outputs)

(* The emitter theorem guarantees acceptance of the generated table.
   Replay is optional. Only print after the entire file succeeds. *)
let certified_file rechecked json checks f =
  match timed parse_s (fun () -> read_text (file_text ~dash_stdin:true f)) with
  | None -> Audit.refuse json (CompilerRefused "the IR text is not read")
  | Some m ->
      match timed lower_s (fun () -> report_words rechecked checks m) with
      | CertifiedWords (md, outputs) ->
          if json then Audit.report ~rechecked md
          else print_pieces (List.map (fun ls () -> Some ls) outputs)
      | CompilerIssue why -> Audit.refuse json why
      | NotCovered (item, why) ->
          let reason, message = match why with
            | GlobalSpelling -> "global-spelling", "global name outside the supported spelling rules"
            | InstructionSet -> "word-instructions", "signature, body or frame size outside the word fragment"
            | BlockCount -> "block-count", "too many blocks for the liveness bound"
            | Encoding -> "word-encoding", "unsupported check, displacement or proof reference" in
          Audit.fail ~item json (4, reason, Printf.sprintf "item %d: %s" item message)
      | TableMismatch ->
          Audit.fail json (4, "certificate-mismatch", "internal error replaying a certified table")

(* `object FILE.ir`, `object-promoted` and `object-allocated`: the
   compiler as `compile` and the others, then the object Encode.v
   makes of its lines, printed as Encode.dump_parts does, which is how
   tests/objdump.py prints GNU as's object of the same text
   (tests/encode.sh). Exits 3, as for a module outside the compiler,
   when a line has no encoding. With NANOFIL_GAS=2.46, code is padded
   as GNU as 2.46 pads it. `shared FILE.ir OUT.so` and the others
   write the shared object Elf.v links from it instead. *)
let object_file ?(mode = `Plain) ?shared f =
  let outside why = prerr_endline ("nanofil-backend: " ^ why); exit 3 in
  match read_text (file_text f) with
  | None -> prerr_endline "nanofil-backend: the IR text is not read"; exit 1
  | Some m ->
      let compiled = match mode with
        | `Plain -> compile m
        | `Promoted -> compile_promoted m
        | `Allocated -> compile_allocated m in
      (match compiled with
       | Refused why -> prerr_endline ("nanofil-backend: " ^ why); exit 1
       | Outside why -> outside why
       | Pieces ps ->
           let lists = List.concat_map (fun p ->
               match p () with
               | None -> outside "a function is outside the subset or has no plan"
               | Some lists -> lists) ps in
           (match timed print_s (fun () -> encode_lines (Sys.getenv_opt "NANOFIL_GAS" = Some "2.46") (List.concat lists)) with
            | Inl o ->
                (match shared with
                 | None ->
                     set_binary_mode_out stdout true;
                     List.iter print_string (dump_parts o)
                 | Some out ->
                     (match so_image o with
                      | Inl bytes ->
                          let oc = open_out_bin out in
                          List.iter (fun b -> output_byte oc (Big_int_Z.int_of_big_int b)) bytes;
                          close_out oc
                      | Inr why -> outside ("not linked: " ^ why)))
            | Inr why -> outside ("no encoding for: " ^ why)));
      if report then Printf.eprintf "nanofil-backend: encode %.3fs\n" !print_s

(* The gate of the reader (tests/read.sh). Stdin is what `nanofil
   read-each FILE...` prints: for each file `read(Module)`, or
   `refused` where Prolog throws. For each file in turn, prints
   `same` if IrText.v reads the module Prolog reads, `both-refuse` if
   neither reads the text, `refused` if only Prolog reads it,
   `DIFFER` if the two modules differ, `ACCEPTED` if only IrText.v
   reads it and `UNREADABLE` if it reads it and this driver cannot
   read Prolog's term; then the file. Each term is on a line of its
   own. *)
let read_files files =
  let lines = ref (String.split_on_char '\n' (In_channel.input_all stdin)) in
  List.iter (fun f ->
      let line = match !lines with
        | l :: r -> lines := r; l
        | [] -> prerr_endline ("nanofil-backend: no term for " ^ f); exit 1 in
      let verdict = match read_text (file_text f) with
        | None -> if line = "refused." then "both-refuse" else "refused"
        | Some m ->
            if line = "refused." then "ACCEPTED"
            else match (try reader line () with _ -> None) with
              | Some (TApp ("read", [t])) -> if term_eqb m t then "same" else "DIFFER"
              | _ -> "UNREADABLE" in
      Printf.printf "%s %s\n" verdict f) files

(* The little-endian words of the file f. *)
let file_words f =
  let s = In_channel.with_open_bin f In_channel.input_all in
  List.init (String.length s / 4) (fun i ->
      Big_int_Z.big_int_of_int (Int32.to_int (String.get_int32_le s (4 * i)) land 0xFFFFFFFF))

(* The NFB gate (tests/nfb.sh, docs/nfb.md). Stdin is what `nanofil
   nfb-terms FILE PREFIX` prints: `nfb_module(Stage, Module)` for each
   stage, whose NFB that command wrote to PREFIX.Stage.nfb. Nfb.v's
   writer must write those very words for the module decode_module
   makes of the term, and its reader must read them back as that
   module. Exits 1 on any difference. *)
let nfb prefix =
  let next = reader (In_channel.input_all stdin) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 1) fmt in
  let encode_s = ref 0.0 and read_s = ref 0.0 and input_s = ref 0.0 in
  let bad = ref 0 in
  let rec go () =
    match timed parse_s next with
    | None -> ()
    | Some (TApp ("nfb_module", [TAtom stage; t])) ->
        let theirs = file_words (prefix ^ "." ^ stage ^ ".nfb") in
        let md = match timed decode_s (fun () -> decode_module t) with
          | Some md -> md
          | None -> fail "%s: not a module" stage in
        (match timed encode_s (fun () -> encode md) with
         | None -> incr bad; Printf.printf "%s: the writer refuses the module\n" stage
         | Some ours ->
             let rec first i xs ys = match xs, ys with
               | [], [] -> None
               | x :: xs', y :: ys' -> if Big_int_Z.eq_big_int x y then first (i + 1) xs' ys' else Some i
               | _ -> Some i in
             (match first 0 ours theirs with
              | None -> ()
              | Some i ->
                  incr bad;
                  let around ws = String.concat " " (List.filteri (fun j _ -> j >= i - 2 && j < i + 4)
                      (List.map (fun w -> Printf.sprintf "%08x" (Big_int_Z.int_of_big_int w)) ws)) in
                  Printf.printf "%s: words differ at %d of %d/%d\n  rocq:   %s\n  prolog: %s\n" stage i
                    (List.length ours) (List.length theirs) (around ours) (around theirs)));
        (match timed input_s (fun () -> decode_input theirs) with
         | Some md' when term_eqb (enc_module md') (enc_module md) -> ()
         | _ -> incr bad; Printf.printf "%s: decode_input does not give the module\n" stage);
        (match timed read_s (fun () -> decode theirs) with
         | None -> incr bad; Printf.printf "%s: the reader refuses the words\n" stage
         | Some md' ->
             if not (term_eqb (enc_module md') (enc_module md)) then begin
               incr bad;
               let path, a, b = first_difference [] (enc_module md') (enc_module md) in
               Printf.printf "%s: read back differs at %s\n  read:   %s\n  module: %s\n" stage
                 (String.concat "." path) (shown a) (shown b)
             end else Printf.printf "%s: same %d words\n" stage (List.length theirs));
        go ()
    | Some t -> fail "not an nfb_module: %s" (shown t)
  in
  go ();
  if report then
    Printf.eprintf "nanofil-backend: parse %.3fs decode_module %.3fs encode %.3fs nfb decode %.3fs nfb decode_input %.3fs\n"
      !parse_s !decode_s !encode_s !read_s !input_s;
  if !bad > 0 then exit 1

(* `nfb-read FILE...`: decode_input on each NFB file, the backend's
   input path without the check of the words' identity; prints each
   module's item count and, with NANOFIL_BACKEND_TIME=1, the CPU
   seconds of reading the bytes and of decoding. *)
let nfb_read files =
  let load_s = ref 0.0 and input_s = ref 0.0 in
  List.iter (fun f ->
      let ws = timed load_s (fun () -> file_words f) in
      match timed input_s (fun () -> decode_input ws) with
      | Some md -> Printf.printf "%s: %d items\n" f (List.length md)
      | None -> Printf.printf "%s: refused\n" f; exit 1) files;
  if report then Printf.eprintf "nanofil-backend: load %.3fs decode_input %.3fs\n" !load_s !input_s

(* Whether the modules ours and theirs are the same term. Prints
   `WHATitems same N differ M` and, for each item that differs, where
   it first does. *)
let same_items what ours theirs =
  let name = function TApp (_, n :: _) -> shown n | t -> shown t in
  match ours, theirs with
  | TApp ("module", [TList xs]), TApp ("module", [TList ys])
    when List.length xs = List.length ys ->
      let same = ref 0 and differ = ref 0 in
      List.iter2 (fun x y ->
          if term_eqb x y then incr same
          else begin
            incr differ;
            let path, a, b = first_difference [] x y in
            Printf.eprintf "%s%s differs at %s\n  rocq:   %s\n  prolog: %s\n" what (name x)
              (String.concat "." path) (shown a) (shown b)
          end) xs ys;
      Printf.printf "%sitems same %d differ %d\n" what !same !differ;
      !differ = 0
  | _ ->
      let path, a, b = first_difference [] ours theirs in
      Printf.eprintf "nanofil-backend: %smodules differ at %s\n  rocq:   %s\n  prolog: %s\n" what
        (String.concat "." path) (shown a) (shown b);
      false

(* The gate of pizlonation (tests/pizlonate.sh). Stdin is what
   `nanofil pizlonate-terms FILE` prints: the module, then what
   pizlonate.pl makes of it. Pizlonate.v must make the same term of
   the first. Prints how many items are the same and, for each that
   is not, where it first differs. Exits 1 on any difference. *)
let pizlonate () =
  let next = reader (In_channel.input_all stdin) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 1) fmt in
  let pass_s = ref 0.0 in
  let before = match timed parse_s next with Some t -> t | None -> fail "no module" in
  let theirs = match timed parse_s next with Some t -> t | None -> fail "no pizlonated module" in
  let ours = match timed pass_s (fun () -> pizlonate_module before) with
    | Some t -> t
    | None -> fail "pizlonation refuses the module" in
  if report then
    Printf.eprintf "nanofil-backend: parse %.3fs pizlonate %.3fs\n" !parse_s !pass_s;
  if not (same_items "" ours theirs) then exit 1

(* How many items of the module after differ from the item at the
   same place in before: what a pass changed. *)
let changed before after =
  match before, after with
  | TApp ("module", [TList xs]), TApp ("module", [TList ys])
    when List.length xs = List.length ys ->
      List.fold_left2 (fun n x y -> if term_eqb x y then n else n + 1) 0 xs ys
  | _ -> if term_eqb before after then 0 else 1

(* The gate of half checks (tests/half-check.sh). Stdin is two
   modules: the checked module before half_check.pl and the checked
   module after it. HalfCheck.v must produce the same term for every
   item inside the core subset (IOutside functions are passed over, as
   in emit and abi) and satisfy half_refines_term. *)
let half_check () =
  let next = reader (In_channel.input_all stdin) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 1) fmt in
  let pass_s = ref 0.0 in
  let before = match timed parse_s next with Some t -> t | None -> fail "no module" in
  let theirs = match timed parse_s next with Some t -> t | None -> fail "no half-checked module" in
  let md_before = match decode_module before with
    | Some md -> md
    | None -> fail "half-check cannot decode input module" in
  let ours = match timed pass_s (fun () -> half_checks_term before) with
    | Some t -> t
    | None -> fail "half-check refuses the module" in
  if report then
    Printf.eprintf "nanofil-backend: parse %.3fs half-check %.3fs\n" !parse_s !pass_s;
  if not (half_refines_term before ours) then fail "half_refines_term rejected half_checks_term output";
  match ours, theirs with
  | TApp ("module", [TList xs]), TApp ("module", [TList ys])
    when List.length xs = List.length ys && List.length xs = List.length md_before ->
      let same = ref 0 and differ = ref 0 and outside = ref 0 and chg = ref 0 in
      let name = function TApp (_, n :: _) -> shown n | t -> shown t in
      let before_items = match before with TApp ("module", [TList bs]) -> bs | _ -> [] in
      List.iter2 (fun (it, (b0, x)) y ->
          match it with
          | IOutside _ -> incr outside
          | _ ->
              if not (term_eqb b0 y) then incr chg;
              if term_eqb x y then incr same
              else begin
                incr differ;
                let path, a, b = first_difference [] x y in
                Printf.eprintf "%s differs at %s\n  rocq:   %s\n  prolog: %s\n" (name x)
                  (String.concat "." path) (shown a) (shown b)
              end)
        (List.combine md_before (List.combine before_items xs)) ys;
      Printf.printf "half-check changes %d items same %d outside %d differ %d\n"
        !chg !same !outside !differ;
      if !differ <> 0 then exit 1
  | _ ->
      if not (same_items "" ours theirs) then exit 1

(* The gate of check reuse (tests/check-reuse.sh). Stdin is two
   modules: the checked module before check_reuse.pl and the checked
   module after reuse_checks/3 in the selected mode. CheckReuse.v must
   produce the same term for every item inside the core subset
   (IOutside functions are passed over) and satisfy reuse_refines_term. *)
let check_reuse mode_name =
  let mode = match mode_name with
    | "plain" -> RPlain
    | "forward" -> RForward
    | "getter" -> RGetter
    | _ -> Printf.eprintf "nanofil-backend: unknown check-reuse mode %s\n" mode_name; exit 2 in
  let next = reader (In_channel.input_all stdin) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 1) fmt in
  let pass_s = ref 0.0 in
  let before = match timed parse_s next with Some t -> t | None -> fail "no module" in
  let theirs = match timed parse_s next with Some t -> t | None -> fail "no reused module" in
  let md_before = match decode_module before with
    | Some md -> md
    | None -> fail "check-reuse cannot decode input module" in
  let ours = match timed pass_s (fun () -> reuse_checks_term mode before) with
    | Some t -> t
    | None -> fail "check-reuse refuses the module" in
  if report then
    Printf.eprintf "nanofil-backend: parse %.3fs check-reuse %.3fs\n" !parse_s !pass_s;
  if not (reuse_refines_term mode before ours) then
    fail "reuse_refines_term rejected reuse_checks_term output";
  match ours, theirs with
  | TApp ("module", [TList xs]), TApp ("module", [TList ys])
    when List.length xs = List.length ys && List.length xs = List.length md_before ->
      let same = ref 0 and differ = ref 0 and outside = ref 0 and chg = ref 0 in
      let name = function TApp (_, n :: _) -> shown n | t -> shown t in
      let before_items = match before with TApp ("module", [TList bs]) -> bs | _ -> [] in
      List.iter2 (fun (it, (b0, x)) y ->
          match it with
          | IOutside _ -> incr outside
          | _ ->
              if not (term_eqb b0 y) then incr chg;
              if term_eqb x y then incr same
              else begin
                incr differ;
                let path, a, b = first_difference [] x y in
                Printf.eprintf "%s differs at %s\n  rocq:   %s\n  prolog: %s\n" (name x)
                  (String.concat "." path) (shown a) (shown b)
              end)
        (List.combine md_before (List.combine before_items xs)) ys;
      Printf.printf "check-reuse(%s) changes %d items same %d outside %d differ %d\n"
        mode_name !chg !same !outside !differ;
      if !differ <> 0 then exit 1
  | _ ->
      if not (same_items "" ours theirs) then exit 1

(* The gate of check renewal (tests/check-renew.sh). Stdin is two
   modules: the checked module before renew_checks/3 and the checked
   module after it in the selected distance mode. CheckRenew.v must
   produce the same term for every item inside the core subset
   (IOutside functions are passed over) and satisfy renew_refines_term. *)
let check_renew dist_name =
  let dist = match dist_name with
    | "zero" -> RNZero
    | "any" -> RNAny
    | "hull" -> RNHull
    | _ -> Printf.eprintf "nanofil-backend: unknown check-renew mode %s\n" dist_name; exit 2 in
  let next = reader (In_channel.input_all stdin) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 1) fmt in
  let pass_s = ref 0.0 in
  let before = match timed parse_s next with Some t -> t | None -> fail "no module" in
  let theirs = match timed parse_s next with Some t -> t | None -> fail "no renewed module" in
  let md_before = match decode_module before with
    | Some md -> md
    | None -> fail "check-renew cannot decode input module" in
  let ours = match timed pass_s (fun () -> renew_checks_term dist before) with
    | Some t -> t
    | None -> fail "check-renew refuses the module" in
  if report then
    Printf.eprintf "nanofil-backend: parse %.3fs check-renew %.3fs\n" !parse_s !pass_s;
  if not (renew_refines_term dist before ours) then
    fail "renew_refines_term rejected renew_checks_term output";
  match ours, theirs with
  | TApp ("module", [TList xs]), TApp ("module", [TList ys])
    when List.length xs = List.length ys && List.length xs = List.length md_before ->
      let same = ref 0 and differ = ref 0 and outside = ref 0 and chg = ref 0 in
      let name = function TApp (_, n :: _) -> shown n | t -> shown t in
      let before_items = match before with TApp ("module", [TList bs]) -> bs | _ -> [] in
      List.iter2 (fun (it, (b0, x)) y ->
          match it with
          | IOutside _ -> incr outside
          | _ ->
              if not (term_eqb b0 y) then incr chg;
              if term_eqb x y then incr same
              else begin
                incr differ;
                let path, a, b = first_difference [] x y in
                Printf.eprintf "%s differs at %s\n  rocq:   %s\n  prolog: %s\n" (name x)
                  (String.concat "." path) (shown a) (shown b)
              end)
        (List.combine md_before (List.combine before_items xs)) ys;
      Printf.printf "check-renew(%s) changes %d items same %d outside %d differ %d\n"
        dist_name !chg !same !outside !differ;
      if !differ <> 0 then exit 1
  | _ ->
      if not (same_items "" ours theirs) then exit 1

(* The gate of range guards (tests/check-guard.sh). Stdin is two
   modules: the checked module before guard_checks/2 (--checks=renew)
   and the checked module after it (--checks=guard). CheckGuard.v must
   produce the same term for every item inside the core subset
   (IOutside functions are passed over) and satisfy guard_refines_term. *)
let check_guard () =
  let next = reader (In_channel.input_all stdin) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 1) fmt in
  let pass_s = ref 0.0 in
  let before = match timed parse_s next with Some t -> t | None -> fail "no module" in
  let theirs = match timed parse_s next with Some t -> t | None -> fail "no guarded module" in
  let md_before = match decode_module before with
    | Some md -> md
    | None -> fail "check-guard cannot decode input module" in
  let ours = match timed pass_s (fun () -> guard_checks_term before) with
    | Some t -> t
    | None -> fail "check-guard refuses the module" in
  if report then
    Printf.eprintf "nanofil-backend: parse %.3fs check-guard %.3fs\n" !parse_s !pass_s;
  if not (guard_refines_term before ours) then
    fail "guard_refines_term rejected guard_checks_term output";
  match ours, theirs with
  | TApp ("module", [TList xs]), TApp ("module", [TList ys])
    when List.length xs = List.length ys && List.length xs = List.length md_before ->
      let same = ref 0 and differ = ref 0 and outside = ref 0 and chg = ref 0 in
      let name = function TApp (_, n :: _) -> shown n | t -> shown t in
      let before_items = match before with TApp ("module", [TList bs]) -> bs | _ -> [] in
      List.iter2 (fun (it, (b0, x)) y ->
          match it with
          | IOutside _ -> incr outside
          | _ ->
              if not (term_eqb b0 y) then incr chg;
              if term_eqb x y then incr same
              else begin
                incr differ;
                let path, a, b = first_difference [] x y in
                Printf.eprintf "%s differs at %s\n  rocq:   %s\n  prolog: %s\n" (name x)
                  (String.concat "." path) (shown a) (shown b)
              end)
        (List.combine md_before (List.combine before_items xs)) ys;
      Printf.printf "check-guard changes %d items same %d outside %d differ %d\n"
        !chg !same !outside !differ;
      if !differ <> 0 then exit 1
  | _ ->
      if not (same_items "" ours theirs) then exit 1

(* The gate of hoisted bounds (tests/check-hoist.sh). Stdin is two
   modules: the checked module before hoist_checks/2 (--checks=renew)
   and the checked module after it (--checks=hoist). CheckHoist.v must
   produce the same term for every item inside the core subset
   (IOutside functions are passed over) and satisfy hoist_refines_term. *)
let check_hoist () =
  let next = reader (In_channel.input_all stdin) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 1) fmt in
  let pass_s = ref 0.0 in
  let before = match timed parse_s next with Some t -> t | None -> fail "no module" in
  let theirs = match timed parse_s next with Some t -> t | None -> fail "no hoisted module" in
  let md_before = match decode_module before with
    | Some md -> md
    | None -> fail "check-hoist cannot decode input module" in
  let ours = match timed pass_s (fun () -> hoist_checks_term before) with
    | Some t -> t
    | None -> fail "check-hoist refuses the module" in
  if report then
    Printf.eprintf "nanofil-backend: parse %.3fs check-hoist %.3fs\n" !parse_s !pass_s;
  if not (hoist_refines_term before ours) then
    fail "hoist_refines_term rejected hoist_checks_term output";
  match ours, theirs with
  | TApp ("module", [TList xs]), TApp ("module", [TList ys])
    when List.length xs = List.length ys && List.length xs = List.length md_before ->
      let same = ref 0 and differ = ref 0 and outside = ref 0 and chg = ref 0 in
      let name = function TApp (_, n :: _) -> shown n | t -> shown t in
      let before_items = match before with TApp ("module", [TList bs]) -> bs | _ -> [] in
      List.iter2 (fun (it, (b0, x)) y ->
          match it with
          | IOutside _ -> incr outside
          | _ ->
              if not (term_eqb b0 y) then incr chg;
              if term_eqb x y then incr same
              else begin
                incr differ;
                let path, a, b = first_difference [] x y in
                Printf.eprintf "%s differs at %s\n  rocq:   %s\n  prolog: %s\n" (name x)
                  (String.concat "." path) (shown a) (shown b)
              end)
        (List.combine md_before (List.combine before_items xs)) ys;
      Printf.printf "check-hoist changes %d items same %d outside %d differ %d\n"
        !chg !same !outside !differ;
      if !differ <> 0 then exit 1
  | _ ->
      if not (same_items "" ours theirs) then exit 1

let schedule () =
  let next = reader (In_channel.input_all stdin) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 1) fmt in
  let pass_s = ref 0.0 in
  let term what = match timed parse_s next with Some t -> t | None -> fail "no %s" what in
  let before = term "module before schedule" in
  let theirs = term "module after schedule" in
  let md_before = match decode_module before with
    | Some md -> md
    | None -> fail "schedule input is not a module" in
  let ours = match timed pass_s (fun () -> schedule_checks_term before) with
    | Some t -> t
    | None -> fail "schedule refuses the module" in
  if report then
    Printf.eprintf "nanofil-backend: parse %.3fs schedule %.3fs\n" !parse_s !pass_s;
  if not (schedule_refines_term before ours) then
    fail "schedule_refines_term rejected schedule_checks_term output";
  match ours, theirs with
  | TApp ("module", [TList xs]), TApp ("module", [TList ys])
    when List.length xs = List.length ys && List.length xs = List.length md_before ->
      let same = ref 0 and differ = ref 0 and outside = ref 0 and chg = ref 0 in
      let name = function TApp (_, n :: _) -> shown n | t -> shown t in
      let before_items = match before with TApp ("module", [TList bs]) -> bs | _ -> [] in
      List.iter2 (fun (it, (b0, x)) y ->
          match it with
          | IOutside _ -> incr outside
          | _ ->
              if not (term_eqb b0 y) then incr chg;
              if term_eqb x y then incr same
              else begin
                incr differ;
                let path, a, b = first_difference [] x y in
                Printf.eprintf "%s differs at %s\n  rocq:   %s\n  prolog: %s\n" (name x)
                  (String.concat "." path) (shown a) (shown b)
              end)
        (List.combine md_before (List.combine before_items xs)) ys;
      Printf.printf "schedule changes %d items same %d outside %d differ %d\n"
        !chg !same !outside !differ;
      if !differ <> 0 then exit 1
  | _ ->
      if not (same_items "" ours theirs) then exit 1

let checks_prefix = "--checks="
let checks_arg arg = arg = "--checks" || String.starts_with ~prefix:checks_prefix arg

let checks_mode mode_str =
  match mode_str with
    | "reference" -> CMReference
    | "reuse" -> CMReuse
    | "renew" -> CMRenew
    | "guard" -> CMGuard
    | "hoist" -> CMHoist
    | "schedule" -> CMSchedule
    | "half" -> CMHalf
    | "forward" -> CMForward
    | "combined" -> CMCombined
    | "hull" -> CMHull
    | "getter" -> CMGetter
    | "extended" -> CMExtended
    | _ -> prerr_endline ("nanofil-backend: unknown checks mode: " ^ mode_str); exit 2

let checks mode_str =
  let mode = checks_mode mode_str in
  let next = reader (In_channel.input_all stdin) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 1) fmt in
  let pass_s = ref 0.0 in
  let term what = match timed parse_s next with Some t -> t | None -> fail "no %s" what in
  let before = term "module before checks" in
  let theirs = term "module after checks" in
  let md_before = match decode_module before with
    | Some md -> md
    | None -> fail "checks input is not a module" in
  let ours = match timed pass_s (fun () -> checks_term mode before) with
    | Some t -> t
    | None -> fail "checks refuses the module" in
  if report then
    Printf.eprintf "nanofil-backend: parse %.3fs checks(%s) %.3fs\n" !parse_s mode_str !pass_s;
  if not (checks_refines_term mode before) then
    fail "checks_refines_term rejected checks_term output";
  match ours, theirs with
  | TApp ("module", [TList xs]), TApp ("module", [TList ys])
    when List.length xs = List.length ys && List.length xs = List.length md_before ->
      let same = ref 0 and differ = ref 0 and outside = ref 0 and chg = ref 0 in
      let name = function TApp (_, n :: _) -> shown n | t -> shown t in
      let before_items = match before with TApp ("module", [TList bs]) -> bs | _ -> [] in
      List.iter2 (fun (it, (b0, x)) y ->
          match it with
          | IOutside _ -> incr outside
          | _ ->
              if not (term_eqb b0 y) then incr chg;
              if term_eqb x y then incr same
              else begin
                incr differ;
                let path, a, b = first_difference [] x y in
                Printf.eprintf "%s differs at %s\n  rocq:   %s\n  prolog: %s\n" (name x)
                  (String.concat "." path) (shown a) (shown b)
              end)
        (List.combine md_before (List.combine before_items xs)) ys;
      Printf.printf "checks(%s) changes %d items same %d outside %d differ %d\n"
        mode_str !chg !same !outside !differ;
      if !differ <> 0 then exit 1
  | _ ->
      if not (same_items "" ours theirs) then exit 1

(* The gate of promotion and copy propagation (tests/promote.sh).
   Stdin is what `nanofil promote-terms FILE` prints: the module, what
   promote.pl makes of it, and what copy.pl makes of that. Promote.v
   must make the second term of the first, and Copy.v the third of
   the second. Prints, for each pass, how many
   items the Prolog pass changed, how many items are the same and, for
   each that is not, where it first differs. Exits 1 on any
   difference. *)
let promote () =
  let next = reader (In_channel.input_all stdin) in
  let fail fmt = Printf.ksprintf (fun m -> prerr_endline ("nanofil-backend: " ^ m); exit 1) fmt in
  let promote_s = ref 0.0 and copy_s = ref 0.0 in
  let term what = match timed parse_s next with Some t -> t | None -> fail "no %s" what in
  let before = term "module" in
  let promoted = term "promoted module" in
  let copied = term "copied module" in
  let ours_promoted = match timed promote_s (fun () -> promote_module before) with
    | Some t -> t
    | None -> fail "promotion refuses the module" in
  let ours = match timed copy_s (fun () -> copy_module promoted) with
    | Some t -> t
    | None -> fail "copy propagation refuses the module" in
  if report then
    Printf.eprintf "nanofil-backend: parse %.3fs promote %.3fs copy %.3fs\n" !parse_s !promote_s
      !copy_s;
  Printf.printf "promote changes %d items\n" (changed before promoted);
  let promote_same = same_items "promote " ours_promoted promoted in
  Printf.printf "copy changes %d items\n" (changed promoted copied);
  let copy_same = same_items "copy " ours copied in
  if not (promote_same && copy_same) then exit 1

(* A minor heap of 32 MB: with OCaml's 2 MB, the plans of a large
   function were promoted while they were built, which cost a
   quarter of the time of SQLite's. *)
let big_minor_heap () = Gc.set { (Gc.get ()) with Gc.minor_heap_size = 4 * 1024 * 1024 }

let allocated_command command options f =
  let audit_command = command = "audit-report" || command = "compile-audited" in
  let certificate = command = "certify-report" || command = "compile-certified" in
  let invalid () =
    prerr_endline ("usage: nanofil-backend " ^ command ^
      (match command with
       | "compile-allocated" -> ""
       | "compile-certified" | "certify-report" -> " [--recheck]"
       | "audit-report" -> " [--contracts | --ir-hints | --calls | --warm-getter=DATA,ITEM]"
       | _ -> " [--contracts | --ir-hints | --calls]") ^
      " [--checks=NAME] FILE.ir|-");
    exit 2 in
  let getter = "--warm-getter=" in
  let index s =
    if s = "" || not (String.for_all (function '0'..'9' -> true | _ -> false) s) then invalid ();
    match int_of_string_opt s with Some i when i >= 0 -> i | _ -> invalid () in
  let rec parse audit mode = function
    | [] ->
        let checks = Option.value ~default:CMReference mode in
        big_minor_heap ();
        (match audit with
         | `Standard when command = "compile-allocated" -> compile_file ~mode:(`Allocated checks) f
         | (`Standard | `Recheck) when certificate ->
             certified_file (audit = `Recheck) (command = "certify-report") checks f
         | `Recheck -> invalid ()
         | (`Calls | `Contracts | `Getter _ | `Hints | `Standard) as other ->
             audited_file other (command = "audit-report") checks f)
    | "--recheck" :: rest when certificate && audit = `Standard ->
        parse `Recheck mode rest
    | ("--contracts" | "--ir-hints" as flag) :: rest
        when audit_command && audit = `Standard ->
        parse (if flag = "--contracts" then `Contracts else `Hints) mode rest
    | "--calls" :: rest when audit_command && audit = `Standard ->
        parse `Calls mode rest
    | opt :: rest when command = "audit-report" && audit = `Standard &&
                       String.starts_with ~prefix:getter opt ->
        let n = String.length getter in
        (match String.split_on_char ',' (String.sub opt n (String.length opt - n)) with
         | [data; item] -> parse (`Getter (index data, index item)) mode rest
         | _ -> invalid ())
    | opt :: rest when Option.is_none mode && String.starts_with ~prefix:checks_prefix opt ->
        let n = String.length checks_prefix in
        let checks = checks_mode (String.sub opt n (String.length opt - n)) in
        parse audit (Some checks) rest
    | _ -> invalid () in
  if checks_arg f || f = "--contracts" || f = "--ir-hints" || f = "--calls" || f = "--recheck" ||
     String.starts_with ~prefix:getter f then invalid ();
  parse `Standard None options

let () =
  match Sys.argv with
  | [| _ |] -> asm ()
  | [| _; "abi" |] -> big_minor_heap (); abi ()
  | [| _; "emit" |] -> big_minor_heap (); emit ()
  | [| _; "module" |] -> big_minor_heap (); whole ()
  | [| _; "compile-terms" |] -> big_minor_heap (); compile_terms ()
  | [| _; "compile"; f |] -> big_minor_heap (); compile_file f
  (* `compile-promoted FILE.ir`: as `compile`, after promotion and copy
     propagation, and with selected branches (compile_promoted in
     Compile.v); tests/compile.sh, with COMMAND=compile-promoted,
     holds it to what `nanofil compile-promoted` prints. *)
  | [| _; "compile-promoted"; f |] -> big_minor_heap (); compile_file ~mode:`Promoted f
  (* A dash reads IR text from stdin. Without --checks the allocator
     still runs the reference checks, as in Compile.compile_allocated. *)
  | [| _; ("compile-allocated" | "compile-audited" | "audit-report" | "compile-certified" | "certify-report" as command); a; b; f |] ->
      allocated_command command [a; b] f
  | [| _; ("compile-allocated" | "compile-audited" | "audit-report" | "compile-certified" | "certify-report" as command); opt; f |] ->
      allocated_command command [opt] f
  | [| _; ("compile-allocated" | "compile-audited" | "audit-report" | "compile-certified" | "certify-report" as command); f |] ->
      allocated_command command [] f
  | [| _; "object"; f |] -> big_minor_heap (); object_file f
  | [| _; "object-promoted"; f |] -> big_minor_heap (); object_file ~mode:`Promoted f
  | [| _; "object-allocated"; f |] -> big_minor_heap (); object_file ~mode:`Allocated f
  | [| _; "shared"; f; out |] -> big_minor_heap (); object_file ~shared:out f
  | [| _; "shared-promoted"; f; out |] -> big_minor_heap (); object_file ~mode:`Promoted ~shared:out f
  | [| _; "shared-allocated"; f; out |] -> big_minor_heap (); object_file ~mode:`Allocated ~shared:out f
  (* `compile-nfb FILE.nfb`: as `compile`, the module read from the NFB
     `nanofil encode-input` writes, by NfbTerm.v's read_term
     (read_encode_term in NfbRead.v); tests/nfb-compile.sh holds it to
     the text's assembly. *)
  | [| _; "compile-nfb"; f |] -> big_minor_heap ();
      (match timed parse_s (fun () -> read_term (file_words f)) with
       | Some (m, _) -> compile_term m
       | None -> prerr_endline "nanofil-backend: the NFB is not read"; exit 1)
  | [| _; "nfb"; prefix |] -> big_minor_heap (); nfb prefix
  | [| _; "pizlonate" |] -> big_minor_heap (); pizlonate ()
  | [| _; "half-check" |] -> big_minor_heap (); half_check ()
  | [| _; "check-reuse"; mode |] -> big_minor_heap (); check_reuse mode
  | [| _; "check-renew"; dist |] -> big_minor_heap (); check_renew dist
  | [| _; "check-guard" |] -> big_minor_heap (); check_guard ()
  | [| _; "check-hoist" |] -> big_minor_heap (); check_hoist ()
  | [| _; "schedule" |] -> big_minor_heap (); schedule ()
  | [| _; "checks"; mode |] -> big_minor_heap (); checks mode
  | [| _; "promote" |] -> big_minor_heap (); promote ()
  | _ when Array.length Sys.argv >= 3 && Sys.argv.(1) = "read" ->
      big_minor_heap (); read_files (List.tl (List.tl (Array.to_list Sys.argv)))
  | _ when Array.length Sys.argv >= 3 && Sys.argv.(1) = "nfb-read" ->
      big_minor_heap (); nfb_read (List.tl (List.tl (Array.to_list Sys.argv)))
  | _ ->
      prerr_endline
        "usage: nanofil-backend compile FILE.ir, compile-promoted FILE.ir, compile-allocated [--checks=NAME] FILE.ir|-, (compile-certified | certify-report) [--recheck] [--checks=NAME] FILE.ir|-, (compile-audited | audit-report) [--contracts | --ir-hints | --calls] [--checks=NAME] FILE.ir|-, audit-report --warm-getter=DATA,ITEM [--checks=NAME] FILE.ir|-, compile-nfb FILE.nfb, or [abi | emit | module | compile-terms | nfb PREFIX | \
         pizlonate | promote] <TERMS, or read FILE.ir... <TERMS, or nfb-read FILE.nfb...";
      exit 2
