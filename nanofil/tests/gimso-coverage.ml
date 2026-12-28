(* Count functions, not occurrences. *)
let reasons = ["Call"; "RawCall"; "LocalAlloc"; "AsmFixed"; "Global";
               "VaArgs"; "VaArg"; "Setjmp"; "CheckLocal"; "variadic"]
let patterns = ["SpanTest"; "Limit"; "RenewIf"; "CheckLimit"]

(* Attribute only the operands plain_inst tests. A direct call already
   fails on its constructor; its callee is not a second failed test. *)
let exclusions f =
  let why = ref [] in
  let add r = why := r :: !why in
  List.iter (fun b ->
    if not (plain_block0 {b with b_insts = []}) then add "Global";
    List.iter (fun i -> if not (plain_inst i) then match i with
      | Call _ -> add "Call"
      | RawCall _ -> add "RawCall"
      | LocalAlloc _ -> add "LocalAlloc"
      | AsmFixed _ -> add "AsmFixed"
      | Let (_, _, op, vs) ->
          if not (List.for_all plain_value vs) then add "Global";
          (match op with VaArgs -> add "VaArgs" | VaArg -> add "VaArg"
           | Setjmp _ -> add "Setjmp" | CheckLocal _ -> add "CheckLocal" | _ -> ())
      | Flight _ | RawStore _ | RawStorePointer _ -> add "Global"
      | _ -> failwith "unclassified plain_inst failure") b.b_insts) f.fn_blocks;
  assert (plain_function f = (!why = []));
  List.sort_uniq compare !why

let dropped f =
  let reads = auxiliary_reads (Option.get (fused_blocks f.fn_params f.fn_blocks)) in
  List.concat_map (fun b -> List.filter_map (fun i ->
    if retains reads i then None else Some (match i with
      | Let (_, _, SpanTest _, _) -> "SpanTest"
      | Let (_, _, Limit _, _) -> "Limit"
      | Let (_, _, RenewIf _, _) -> "RenewIf"
      | Let (_, _, CheckLimit _, _) -> "CheckLimit"
      | _ -> failwith "unclassified retained_reads failure")) b.b_insts) f.fn_blocks
  |> List.sort_uniq compare

let reg r =
  if String.starts_with ~prefix:"xmm" r then "xmm"
  else if String.starts_with ~prefix:"st" r then "st" else "reg"

let rec shape = function
  | OImm _ -> "imm" | OReg r -> reg r | OMem _ -> "mem"
  | OMemIndex _ -> "indexed" | OMemScale _ -> "scaled" | ORip _ -> "rip"
  | OGotpcrel _ -> "got" | OPlt _ -> "plt" | OGottpoff _ -> "gottpoff"
  | OFs o -> "fs:" ^ shape o | OSym _ -> "sym" | OInd o -> "*" ^ shape o

let count table k = Option.value ~default:0 (Hashtbl.find_opt table k)
let total = Hashtbl.create 128
let uncontracted = "uncontracted "
let measure dir =
  let stats = Hashtbl.create 128 in
  let inc k = Hashtbl.replace stats k (count stats k + 1) in
  let lines decode ls =
    let rejected = ref [] in
    let structural = ref true in
    List.iter (function
      | Label _ | Dir _ -> ()
      | (Fixed _ | Ins _) as l ->
          inc "instructions";
          let op, rule = decode l in
          if Option.is_some op then inc "decoded";
          (match op with
           | Some (Basic (Invoke name)) when not rule ->
               inc (uncontracted ^ name); inc "steppable with any helpers"
           | _ when not rule -> structural := false
           | _ -> inc "steppable with any helpers");
          (match l, op with
           | Ins ("call", None, [OSym _]), Some (Direct _) -> inc "call sym local"
           | Ins ("call", None, [OSym _]), _ ->
               inc (if rule then "call sym helper" else "call sym neither")
           | _ -> ());
          if rule then inc "steppable" else (
            let key = match l with
              | Fixed m -> fixed_name m
              | Ins (m,s,args) -> m ^ Option.value ~default:"" s ^ " " ^
                                  String.concat "," (List.map shape args)
              | _ -> assert false in
            inc ((if Option.is_none op then "reject " else "no rule ") ^ key);
            rejected := key :: !rejected)) ls;
    !structural, List.sort_uniq compare !rejected in
  Printf.eprintf "Measuring %s\n%!" dir;
  Sys.readdir dir |> Array.iter (fun file -> if Filename.check_suffix file ".terms" then (
    let text = In_channel.with_open_bin (Filename.concat dir file) In_channel.input_all in
    let md = Option.get (decode_module (Option.get (reader text ()))) in
    let sy = module_symbols md in
    inc "modules";
    let outputs = List.map (fun piece -> Option.get (piece ())) (module_code_allocated md) in
    (* Only direct calls consult the file in file_decode. Supply the matching
       label alone: the count needs presence, never the numeric destination.
       Scanning millions of SQLite lines for each call would be quadratic. *)
    let labels = Hashtbl.create 128 in
    List.iter (List.iter (List.iter (function
      | Label (LSym name) as l -> Hashtbl.replace labels name [l]
      | _ -> ()))) outputs;
    let decode l =
      let code = match l with
        | Ins ("call", None, [OSym (ELit (LSym name)) | OPlt (LSym name)]) ->
            Option.value ~default:[] (Hashtbl.find_opt labels name)
        | _ -> [] in
      let op = file_decode code l in
      op, (match op with
        | None -> false
        | Some (Basic (Invoke name)) -> List.mem name known_helpers
        | Some (Basic (Ordinary i)) -> modeled i
        | Some (Basic (Jump (None, name))) -> Hashtbl.mem labels name
        | Some _ -> true) in
    let all_plain = ref true and eligible = ref 0 in
    let rec pieces items = function
      | [] -> assert (items = [])
      | code :: rest ->
          match items, code with
          | IFunc f :: tail, [ls] ->
              inc "functions";
              let why = exclusions f and lost = dropped f and structural, rejects = lines decode ls in
              if structural then inc "complete with any helpers";
              if rejects = [] then inc "complete functions";
              if why = [] then (
                inc "plain";
                let pl = Option.get (lower_function sy f) in
                let rc = Option.get (allocated_context sy f pl) in
                List.iter (fun b ->
                  let direct t tag = redge_moves rc b.eb_label t tag = [] in
                  inc "plain ejump";
                  (match b.eb_jump with
                   | EJumpPlain (PJump (JGoto t)) when direct t "j" -> inc "direct goto"
                   | EJumpPlain (PJump (JBranch (_, t, f))) when direct t "t" && direct f "f" ->
                       inc "direct branch"
                   | EJumpPlain (PReturnValue (RClass (W | L), _, Registers))
                     when not rc.rc_framed && rc.rc_saves = [] -> inc "leaf scalar return"
                   | _ -> ());
                  List.iter (fun ei ->
                  inc "plain einst";
                  (* The copy proofs also need live operand and frame facts at the cut. *)
                  match ei with
                  | EPlain (_, PInst (FPlain (Let (_, (W | L), (Shl | Shr | Sar), [_; Tmp _])))) ->
                      inc "variable shifts"
                  | EPlain (_, PInst (FPlain (Let (_, (W | L), Copy, [Const _])))) ->
                      inc "immediate copies"
                  | EPlain (_, PInst (FPlain (Let (d, ((W | L) as k), Copy, [Tmp src])))) ->
                      inc "plain integer tmp copies";
                      (match nm_find src rc.rc_reg, nm_find d rc.rc_reg with
                       | Some _, Some _ ->
                           if reinst_lines rc b.eb_label ei = [] then inc "coalesced copies"
                           else inc (if k = W then "register W" else "register L")
                       | _ -> inc "slot copies")
                  | _ -> ()) b.eb_insts) (allocated_blocks pl))
              else all_plain := false;
              let call r = r = "Call" || r = "RawCall" in
              if List.exists call why then inc "either call";
              if why <> [] && List.for_all call why then inc "only calls";
              (* Also count literal Global occurrences in rejected constructors. *)
              let global v = not (plain_value v) in
              if List.mem "Global" why || List.exists (fun b -> List.exists (function
                | Call (_, v, args) | RawCall (_, v, args) ->
                    global v || List.exists (fun (Arg (_, a)) -> global a) args
                | AsmFixed (_, ins, _) -> List.exists (fun (_, v) -> global v) ins
                | _ -> false) b.b_insts) f.fn_blocks then inc "any Global";
              List.iter inc why;
              (match why with [r] -> inc ("only " ^ r) | _ -> ());
              List.iter inc lost;
              if lost <> [] then inc "lost";
              if why = [] && lost = [] then (
                inc "plain+reads";
                List.iter (fun k -> inc ("blocked " ^ k)) rejects;
                (* Regs and Emit put the implementation's .size before
                   the getter and generic entry. Keep these in the ceiling,
                   but isolate their cost for planning selection proofs. *)
                let rec body = function
                  | [] -> failwith "missing implementation .size"
                  | Dir (DSize _) :: _ -> true
                  | ((Fixed _ | Ins _) as l) :: rest -> snd (decode l) && body rest
                  | _ :: rest -> body rest in
                if body ls then inc "implementation only";
                if rejects = [] then (inc "ceiling"; incr eligible));
              pieces tail rest
          | IFunc _ :: _, _ -> failwith "unexpected function piece"
          | _ -> List.iter (fun ls -> ignore (lines decode ls)) code;
                 pieces (if items = [] then [] else List.tl items) rest in
    pieces md outputs;
    if !all_plain then (inc "plain modules";
      Hashtbl.replace stats "ceiling in plain modules" (count stats "ceiling in plain modules" + !eligible))));
  Hashtbl.iter (fun k n -> Hashtbl.replace total k (count total k + n)) stats;
  stats

let () =
  let sets = List.map measure (List.tl (Array.to_list Sys.argv)) @ [total] in
  let row k = Printf.printf "%-32s" k;
    List.iter (fun t -> Printf.printf " %10d" (count t k)) sets; print_newline () in
  print_endline "Steppable counts instruction rules, assuming mapped operands and linked data.";
  print_endline "External calls require a named audit contract. The 'any helpers' rows relax only that test.";
  print_endline "Complete functions include getters and generic entries, regardless of reachability.";
  Printf.printf "%-32s %10s %10s %10s %10s %10s %10s\n" "" "corpus" "hello" "zlib" "Lua" "SQLite" "total";
  List.iter row ["modules"; "functions"; "plain"; "plain modules"];
  List.iter row ["plain einst"; "plain integer tmp copies"; "coalesced copies"; "register W"; "register L";
    "slot copies"; "immediate copies"; "variable shifts"; "plain ejump"; "direct goto"; "direct branch";
    "leaf scalar return"];
  List.iter (fun r -> row r; row ("only " ^ r)) reasons;
  List.iter row (["either call"; "only calls"; "any Global"] @ patterns @
    ["lost"; "instructions"; "decoded"; "steppable"; "complete functions";
     "steppable with any helpers"; "complete with any helpers";
     "call sym local"; "call sym helper"; "call sym neither";
     "plain+reads"; "implementation only"; "ceiling"; "ceiling in plain modules"]);
  let ranked prefix t = Hashtbl.to_seq_keys t |> Seq.filter (String.starts_with ~prefix)
    |> List.of_seq |> List.sort (fun a b -> compare (count t b, a) (count t a, b)) in
  let top prefix t = List.take 5 (ranked prefix t) in
  List.concat_map (top "reject ") sets |> List.sort_uniq String.compare
    |> List.stable_sort (fun a b -> compare (count total b) (count total a)) |> List.iter row;
  List.iter row (top "no rule " total);
  List.iter row (top "blocked " total);
  print_endline "\nExternal calls without a named contract (all modules):";
  let start = String.length uncontracted in
  List.iter (fun key -> Printf.printf "%10d  %s\n" (count total key)
    (String.sub key start (String.length key - start))) (ranked uncontracted total)
