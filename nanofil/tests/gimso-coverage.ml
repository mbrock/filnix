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
let measure dir =
  let stats = Hashtbl.create 128 in
  let inc k = Hashtbl.replace stats k (count stats k + 1) in
  let lines ls =
    let rejected = ref [] in
    List.iter (function
      | Label _ | Dir _ -> ()
      | (Fixed _ | Ins _) as l ->
          inc "instructions";
          if Option.is_some (audit_decode l) then inc "decoded" else (
            let key = match l with
              | Fixed m -> fixed_name m
              | Ins (m,s,args) -> m ^ Option.value ~default:"" s ^ " " ^
                                  String.concat "," (List.map shape args)
              | _ -> assert false in
            inc ("reject " ^ key);
            rejected := key :: !rejected)) ls;
    List.sort_uniq compare !rejected in
  Printf.eprintf "Measuring %s\n%!" dir;
  Sys.readdir dir |> Array.iter (fun file -> if Filename.check_suffix file ".terms" then (
    let text = In_channel.with_open_bin (Filename.concat dir file) In_channel.input_all in
    let md = Option.get (decode_module (Option.get (reader text ()))) in
    let sy = module_symbols md in
    inc "modules";
    let all_plain = ref true and eligible = ref 0 in
    let rec pieces items = function
      | [] -> assert (items = [])
      | piece :: rest ->
          let code = Option.get (piece ()) in
          match items, code with
          | IFunc f :: tail, [ls] ->
              inc "functions";
              let why = exclusions f and lost = dropped f and rejects = lines ls in
              if why = [] then (
                inc "plain";
                let pl = Option.get (lower_function sy f) in
                let rc = Option.get (allocated_context sy f pl) in
                List.iter (fun b -> List.iter (fun ei ->
                  inc "plain einst";
                  (* Count the shapes of register_copy and coalesced_copy.
                     The proofs also need live operand facts at the cut. *)
                  match ei with
                  | EPlain (_, PInst (FPlain (Let (d, ((W | L) as k), Copy, [Tmp src])))) ->
                      inc "plain integer tmp copies";
                      (match nm_find src rc.rc_reg, nm_find d rc.rc_reg with
                       | Some _, Some _ ->
                           if reinst_lines rc b.eb_label ei = [] then inc "coalesced copies"
                           else inc (if k = W then "register W" else "register L")
                       | _ -> ())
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
                  | ((Fixed _ | Ins _) as l) :: rest -> Option.is_some (audit_decode l) && body rest
                  | _ :: rest -> body rest in
                if body ls then inc "implementation only";
                if rejects = [] then (inc "ceiling"; incr eligible));
              pieces tail rest
          | IFunc _ :: _, _ -> failwith "unexpected function piece"
          | _ -> List.iter (fun ls -> ignore (lines ls)) code;
                 pieces (if items = [] then [] else List.tl items) rest in
    pieces md (module_code_allocated md);
    if !all_plain then (inc "plain modules";
      Hashtbl.replace stats "ceiling in plain modules" (count stats "ceiling in plain modules" + !eligible))));
  Hashtbl.iter (fun k n -> Hashtbl.replace total k (count total k + n)) stats;
  stats

let () =
  let sets = List.map measure (List.tl (Array.to_list Sys.argv)) @ [total] in
  let row k = Printf.printf "%-32s" k;
    List.iter (fun t -> Printf.printf " %10d" (count t k)) sets; print_newline () in
  Printf.printf "%-32s %10s %10s %10s %10s %10s %10s\n" "" "corpus" "hello" "zlib" "Lua" "SQLite" "total";
  List.iter row ["modules"; "functions"; "plain"; "plain modules"];
  List.iter row ["plain einst"; "plain integer tmp copies"; "coalesced copies"; "register W"; "register L"];
  List.iter (fun r -> row r; row ("only " ^ r)) reasons;
  List.iter row (["either call"; "only calls"; "any Global"] @ patterns @
    ["lost"; "instructions"; "decoded"; "plain+reads"; "implementation only"; "ceiling"; "ceiling in plain modules"]);
  let top prefix t = Hashtbl.to_seq_keys t |> Seq.filter (String.starts_with ~prefix)
    |> List.of_seq |> List.sort (fun a b -> compare (count t b, a) (count t a, b)) |> List.take 5 in
  List.concat_map (top "reject ") sets |> List.sort_uniq String.compare
    |> List.stable_sort (fun a b -> compare (count total b) (count total a)) |> List.iter row;
  List.iter row (top "blocked " total)
