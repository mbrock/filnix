(* Count functions, not occurrences. *)
let reasons = ["Call"; "RawCall"; "LocalAlloc"; "AsmFixed"; "Global";
               "VaArgs"; "VaArg"; "Setjmp"; "CheckLocal"; "variadic"]
let patterns = ["SpanTest"; "Limit"; "RenewIf"; "CheckLimit"]

(* Attribute only the operands plain_inst tests. A direct call already
   fails on its constructor; its callee is not a second failed test.
   The compiler emits a function that calls setjmp without the register
   allocator. Its allocated context describes no emitted code, so we
   exclude it here even though the allocation proof accepts it. *)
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
           | CheckLocal _ -> add "CheckLocal" | _ -> ())
      | Flight _ | RawStore _ | RawStorePointer _ -> add "Global"
      | _ -> failwith "unclassified plain_inst failure") b.b_insts) f.fn_blocks;
  assert (plain_function f = (!why = []));
  if setjmp_func f then add "Setjmp";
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

(* Count one family per allocated group. Operand shapes and ABI actions
   refine those counts; a call can have several actions and several words. *)
let cls = function
  | W -> "W" | L -> "L" | P -> "P" | A -> "A" | F -> "F"
  | Single -> "S" | Double -> "D" | Extended -> "X"

let operator = function
  | Add -> "add" | Sub -> "sub" | Mul -> "mul" | Div -> "div" | Udiv -> "udiv"
  | Rem -> "rem" | Urem -> "urem" | And -> "and" | Or -> "or" | Xor -> "xor"
  | Sar -> "sar" | Shr -> "shr" | Shl -> "shl" | Neg -> "neg" | Copy -> "copy"
  | Ptoi -> "ptoi" | Itop -> "itop" | Select -> "select" | Cmp _ -> "compare"
  | Ext _ -> "extend" | ExtF _ -> "extend float" | Truncd -> "truncd" | Truncx -> "truncx"
  | FloatToInt _ -> "float to int" | IntToFloat _ -> "int to float" | Cast -> "cast"
  | Sqrt -> "sqrt" | Alloc _ -> "allocate" | Check _ -> "check" | CheckAhead _ -> "ahead"
  | Renew _ -> "renew" | RenewHull _ -> "renew hull" | HalfCheck _ -> "half check"
  | SpanTest _ -> "span" | RenewIf _ -> "renew if" | Limit _ -> "limit" | CheckLimit _ -> "check limit"
  | CheckLocal _ -> "check local" | CheckFunction -> "check function" | RawLoad _ -> "raw load"
  | RawLoadPointer _ -> "raw pointer load" | RawCas _ -> "raw CAS" | VaArgs -> "vaargs"
  | VaArg -> "vaarg" | Setjmp _ -> "setjmp"

let transfer = function
  | ALoad _ -> "scalar load" | AStore _ -> "scalar store"
  | ALoadPointer _ -> "pointer load" | AStorePointer _ -> "pointer store"
  | ATouch _ -> "touch" | ACas _ -> "CAS"

let family inc rc =
  let home n = if Option.is_some (nm_find n rc.rc_reg) then "R" else "S" in
  let operand = function Tmp n -> home n | Const _ -> "I" | Global _ -> "G" in
  let operation prefix d k op args =
    let family = prefix ^ operator op in
    let width = match op with Cmp (_, ck) -> cls ck ^ ">" ^ k | _ -> k in
    inc ("shape " ^ family ^ " " ^ width ^ " " ^ String.concat "" (List.map operand args) ^ ">" ^ home d);
    family in
  let words key xs = List.iter (fun _ -> inc ("word " ^ key)) xs in
  let results = function ChSlots xs -> words "result" xs | ChTyped xs -> words "result" xs
    | ChFloat _ -> inc "word result" in
  let action = function
    | AOrigin -> "origin" | AReserveResult _ -> "reserve" | AReleaseResult _ -> "release"
    | AInvoke (_, _, ws) -> words "argument" ws; "invoke"
    | AResult (_, ch) -> results ch; "result"
    | ADispatch (_, _, _, ws, ch, _, args, _, res) ->
        words "argument" ws; results ch; words "generic argument cell" args; words "generic result cell" res; "dispatch"
    | AGetter _ -> "getter" | ACopyFilter _ -> "filter" | ACopyJoin -> "join"
    | ASnapshotCursor _ -> "snapshot" | AConsumeVa _ -> "consume" | AInitializeLocal _ -> "local"
    | AReturnsTwice _ -> "returns twice" in
  function
  | EFlightFused (_, _, _, _, _, _, _, a) -> "flight check + " ^ transfer a
  | EPlain (_, PAbi acts) ->
      let names = List.map action acts in
      List.iter (fun k -> inc ("action " ^ k)) names;
      if List.mem "dispatch" names then "indirect call" else if List.mem "invoke" names then "direct call"
      else "ABI " ^ String.concat "+" names
  | EPlain (_, PInst i) -> match i with
    | FFused (op, a) -> operator op ^ " + " ^ transfer a
    | FReused a -> "reuse + " ^ transfer a
    | FCall _ -> "call"
    | FPlain (Let (d, k, op, args)) -> operation "" d (cls k) op args
    | FPlain (Flight (d, op, args, lower)) ->
        (match op, args, lower with
         | Add, [FAddress (Tmp p); FValue (Const n)], LowerOf (Tmp q)
           when p = q && home p = "R" && home d = "R" ->
             let prefix = if shared_lower rc.rc_cx lower d then "shared" else "moved" in
             let form = match integer_immediate false n with
               | None -> "wide" | Some v when Big_int_Z.sign_big_int v = 0 -> "zero"
               | Some _ -> if nm_find p rc.rc_reg = nm_find d rc.rc_reg then "add" else "lea" in
             inc ("flight " ^ prefix ^ " " ^ form)
         | _ -> ());
        operation "flight " d "P" op (List.map (function FAddress v | FValue v -> v) args)
    | FPlain Fence -> "fence" | FPlain (AsmFixed _) -> "fixed asm"
    | FPlain _ -> failwith "unclassified plain instruction"

let terminator inc rc b =
  let edges = ejump_targets b.eb_jump in
  let tags = match edges with [] -> [] | [_] -> ["j"] | [_;_] -> ["t";"f"] | _ -> assert false in
  let moves = List.map2 (fun t tag ->
    (match t with Poll _ -> inc "poll edges" | To _ -> ());
    redge_moves rc b.eb_label t tag <> []) edges tags in
  let kind = match b.eb_jump with
    | EJumpCmp _ -> "compare branch" | EJumpLetCmp (_, _, op, _, _, _, _, _, _) -> operator op ^ " + compare branch"
    | EJumpPlain j -> match j with
      | PJump (JGoto _) -> "goto" | PJump (JBranch _) -> "branch" | PJump JUnreachable -> "unreachable"
      | PJump _ -> failwith "unlowered return"
      | PReturnValue (RClass k, _, _) -> "return " ^ cls k | PReturnValue _ -> "return value"
      | PReturnVoid _ -> "return void" | PReturnBuffer _ -> "return buffer" | PReturnData _ -> "return data"
      | PReturnTyped _ -> "return typed" | PReturnRegisters _ -> "return registers" in
  let suffix = match moves with
    | [] when kind = "unreachable" -> ""
    | [] -> (if rc.rc_framed then " frame" else " leaf") ^ (if rc.rc_saves = [] then "" else " restores")
    | _ -> if List.exists Fun.id moves then " moves" else " direct" in
  inc ("jump " ^ kind ^ suffix);
  if List.exists (function Poll _ -> true | To _ -> false) edges then kind ^ " poll"
  else kind ^ suffix

let candidates = ref []

(* Keep the rejected items of a function separate from those of its
   neighbours. A module needs the union, even for functions with no misses. *)
module Kinds = Set.Make(String)
let blockers = ref []
let module_blocks = ref []

let report_blockers () =
  let groups = Hashtbl.create 1024 in
  List.iter (function
    | _, Some kinds -> let key = Kinds.elements kinds in Hashtbl.replace groups key (1 + count groups key)
    | _, None -> ()) !blockers;
  let own = count total "own items in family" and covered = count total "covered functions" in
  assert (List.length !blockers = count total "functions" - covered);
  assert (count groups [] = own - covered);
  Hashtbl.remove groups [];
  let sets = Hashtbl.to_seq groups |> List.of_seq
    |> List.sort (fun (a,n) (b,m) -> compare (m,a) (n,b)) in
  let frequency = Hashtbl.create 128 in
  List.iter (fun (ks,n) -> List.iter (fun k -> Hashtbl.replace frequency k (count frequency k + n)) ks) sets;
  assert (List.fold_left (fun sum (_,n) -> sum + n) own sets + count total "no driver plan" = count total "functions");
  Printf.printf "\nOutside covered modules: %d functions pass individually; %d have no driver plan. Both are excluded from nonempty sets.\n"
    (own - covered) (count total "no driver plan");
  print_endline "Only blocker | Any occurrence | Rejected kind";
  Hashtbl.to_seq_keys frequency |> List.of_seq
  |> List.sort (fun a b -> compare (count groups [b],count frequency b,a) (count groups [a],count frequency a,b))
  |> List.iter (fun k -> Printf.printf "%d | %d | %s\n" (count groups [k]) (count frequency k) k);
  print_endline "\nFunctions | Ten most common nonempty blocker sets";
  List.take 10 sets |> List.iter (fun (ks,n) -> Printf.printf "%d | %s\n" n (String.concat ", " ks));
  print_endline "\nGreedy order maximizes newly passing individual functions, breaking ties by frequency then name.";
  print_endline "The module column applies the same order without relaxing allocation or planning. These are projections, not proofs.";
  print_endline "Gain | Individual functions | Functions in covered modules | Kind";
  Printf.printf "0 | %d | %d | baseline\n" own covered;
  let rec greedy landed passing remaining =
    let gains = Hashtbl.create 128 in
    List.iter (fun (ks,n) -> match ks with
      | [k] -> Hashtbl.replace gains k (n + count gains k)
      | _ -> ()) remaining;
    let choices = Hashtbl.to_seq_keys frequency |> Seq.filter (fun k -> not (Kinds.mem k landed))
      |> List.of_seq |> List.sort (fun a b -> compare (count gains b,count frequency b,a) (count gains a,count frequency a,b)) in
    match choices with
    | [] -> assert (remaining = [])
    | k::_ ->
        let gain = count gains k and landed = Kinds.add k landed in
        let modules = List.fold_left (fun acc (ks,n) -> if Kinds.subset ks landed then acc+n else acc) 0 !module_blocks in
        Printf.printf "%d | %d | %d | %s\n" gain (passing+gain) modules k;
        greedy landed (passing+gain) (List.filter_map (fun (ks,n) ->
          match List.filter ((<>) k) ks with [] -> None | rest -> Some (rest,n)) remaining) in
  greedy Kinds.empty own sets;
  print_endline "\nDataset/module:index:function | Rejected item kinds outside covered modules";
  List.sort compare !blockers |> List.iter (fun (name,ks) -> Printf.printf "%s | %s\n" name (match ks with
    | None -> "no driver plan" | Some ks when Kinds.is_empty ks -> "none (module only)"
    | Some ks -> String.concat ", " (Kinds.elements ks)))

(* Follow load_item and store_item in pattern and guard order. The
   histogram counts a site once even if several operands are spilled. *)
let full_checks = ["check + scalar load"; "flight check + scalar load";
                   "check + scalar store"; "flight check + scalar store"]

let access_miss x ord eb off op =
  let rc = x.context in
  let missing n = Option.is_none (nm_find n rc.rc_reg) in
  let location n role = role ^ (if spilled x n then " slot" else " without home") in
  let check p ptr delta n r al a data k z =
    match a, delta, data with
    | _ when missing p -> location p "pointer"
    | ALoad (d,_,_,_,_),_,_ when missing d -> location d "destination"
    | _ when Option.is_none (slot rc.rc_cx (KLower (KTmp p))) -> "missing lower slot"
    | _,Some (Const i),_ when Option.is_none (integer_immediate false i) -> "displacement"
    | _,Some (Tmp i),_ when not (temp x i L) -> "index class"
    | _,Some (Tmp i),_ when not (kept x i) -> "index not kept"
    | _,Some (Tmp i),_ when missing i -> location i "index"
    | _,Some (Global _),_ -> "global index"
    | _ when not rc.rc_framed -> "frameless"
    | _ when not (has_kind x n r al) -> "check kind"
    | _ when Big_int_Z.gt_big_int (operand_size z) n -> "width exceeds check"
    | _ when not (temp x p P) -> "pointer class"
    | _ when not (kept x p) -> "base not kept"
    | _,_,Global _ -> "global value"
    | _,_,Tmp d when not (temp x d k) -> "data class"
    | _,_,Tmp d when not (kept x d) -> "data not kept"
    | _,_,Tmp d when missing d -> location d "value"
    | _,Some _,_ when not (temp x ptr P) -> "folded pointer class"
    | _,Some _,_ when kept x ptr -> "folded pointer kept"
    | _ -> match List.nth_opt x.fn.fn_blocks ord with
      | None -> "missing block"
      | Some b when not (original_at true b eb off op) ->
          let start = preceding (List.take off eb.eb_insts) in
          let chunk = List.filter unlocated b.b_insts |> List.drop start |> List.take (source_count op) in
          let reason = match List.find (fun i -> not (source_check true i)) chunk with
            | Let (_,_,CheckAhead _,_) -> "CheckAhead"
            | Let (_,_,RenewIf _,_) -> "RenewIf"
            | Let (_,_,CheckLimit _,_) -> "CheckLimit"
            | _ -> assert false in
          "original_at: " ^ reason
      | Some _ when not (List.for_all no_local (emitted x)) -> "no_local"
      | Some _ -> failwith "unclassified full-check rejection" in
  let zero i = Big_int_Z.sign_big_int i = 0 in
  let access base n r al a =
    let address use = match base with
      | None -> use, use, None
      | Some (p, ptr, delta) -> p, ptr, Some delta in
    match a with
    | AStore _ when base = None && r <> Write -> "read-only check"
    | ALoad (_,_,_,off,_) | AStore (_,off,_,_) when not (zero off) -> "access offset"
    | ALoad (d,k,t,_,AtValue (Tmp use)) ->
        let p,ptr,delta = address use in
        if ptr <> use then "pointer mismatch" else
        (match integer_load t k with None -> "load type"
         | Some z -> check p ptr delta n r al a (Tmp d) k z)
    | AStore (w,_,d,AtValue (Tmp use)) ->
        let p,ptr,delta = address use in
        if ptr <> use then "pointer mismatch" else if r <> Write then "read-only check" else
        (match integer_store_size w, width_value_class w with
         | Some z, Some k -> check p ptr delta n r al a d k z
         | _ -> "store type")
    | _ -> "address form" in
  match op with
  | EPlain (_, PInst (FFused (Check (off,n,r,al), a))) ->
      if not (zero off) then "check offset" else access None n r al a
  | EFlightFused (_,_,ptr,Add,[FAddress (Tmp p); FValue delta],LowerOf (Tmp base),ck,a) ->
      if p <> base then "lower mismatch" else
      access (Some (p,ptr,delta)) ck.ck_size (if ck.ck_write then Write else Read) ck.ck_align a
  | EFlightFused (_,_,_,Add,_,_,_,_) -> "other address addition"
  | EFlightFused (_,_,_,o,_,_,_,_) -> "address " ^ operator o
  | _ -> assert false

(* The extracted family decides admission. *)
let selection inc blocks rejected (x, ok) =
  let f = x.fn and pl = x.lowered and rc = x.context in
  let tally kind = inc ((if ok then "accepted " else "excluded ") ^ kind) in
  let block kind = if not ok then rejected := Kinds.add kind !rejected in
  (* SelectDriver.emitted rebuilds the allocated blocks at each terminator.
     Look up the following label in the same array throughout the function. *)
  let silent = match x.action0 with
    | Terminator (n, b) ->
        let next = if n + 1 = Array.length blocks then None else Some blocks.(n + 1).eb_label in
        rejump_lines rc b.eb_label next b.eb_jump = []
    | Instruction (_, b, _, op) -> reinst_lines rc b.eb_label op = []
    | BlockEntry _ -> true
    | Entry | PrivateEntry -> emitted x = [] in
  if silent then (
    let kind = match x.action0 with
      | Entry -> "entry" | PrivateEntry -> "private entry" | BlockEntry _ -> "block entry"
      | Instruction (_, _, _, op) -> family ignore rc op
      | Terminator (_, {eb_jump = EJumpPlain (PJump (JGoto _)); _}) -> "goto"
      | Terminator _ -> "other terminator" in
    inc ("zero lines: " ^ kind);
    (match x.action0 with
     | Instruction (_, _, _, EPlain (_, PInst (FPlain (Let (d, L, Ptoi, [Tmp src])))))
       when has_temp x src P && has_temp x d L && shared_register x d src ->
         inc "erased P to L in same register"
     | _ -> ());
    if ok then inc ("accepted zero lines: " ^ kind));
  (match x.action0 with
   | Instruction (_, _, _, EPlain (_, PInst (FPlain (Flight (_, ((Copy | Add) as op), _, lower))))) when not ok ->
       let donor = match lower with
         | LowerNone -> "none" | LowerOf (Tmp _) -> "temporary"
         | LowerOf (Const _) -> "constant" | LowerOf (Global _) -> "global" in
       inc ("rejected lower: " ^ operator op ^ " " ^ donor)
   | Instruction (_, _, _, EPlain (_, PInst (FPlain (Let (d, ((W | L) as k), Copy, [src]))))) when not ok ->
       if not (has_temp x d k) then inc "copy: destination class";
       if not (writes_reg x d || spilled x d) then inc "copy: destination home";
       if not (word_input x k src || (k = W && word_input x L src)) then inc (match src with
         | Tmp n -> (match List.assoc_opt n (placement_of x).pm_temps with
             | Some actual when actual <> k -> "copy: source " ^ cls actual ^ " to " ^ cls k
             | Some _ -> "copy: source home" | None -> "copy: missing temporary")
         | _ -> "copy: non-temporary source");
       if not (plain_lines x) then inc (if silent then "copy: erased" else "copy: line shape")
   | _ -> ());
  match x.action0 with
  | Entry ->
      block "entry";
      tally "entries";
      if not ok then (
        let add why = inc ("entry: " ^ why) in
        if local_objects f <> [] then add "local objects";
        if variadic_func f then add "variadic";
        if pl.pl_return <> Registers then add "result buffer";
        (match f.fn_blocks with [] -> add "no block" | b::_ when b.b_phis <> [] -> add "phis" | _ -> ());
        if Big_int_Z.sign_big_int (depth rc) < 0 || not (fits_signed S32 (depth rc)) then add "frame depth";
        if Big_int_Z.sign_big_int (stack_words f) < 0 then add "negative stack words";
        if not (free_homes rc (allocated_placement f pl rc)) then add "temporary homes";
        if not (checked_image f pl rc) then add "prologue image")
  | PrivateEntry -> block "private entry"; tally "private entries"
  | BlockEntry _ -> block "block entry"; tally "block entries"
  | Instruction (ord, eb, off, op) ->
      let k = family ignore rc op in block k; tally ("op " ^ k);
      (match op with
       | EPlain (_, PInst (FPlain (Let (_, ((Single | Double) as dst), IntToFloat (L, Unsigned), _)))) ->
           tally ("unsigned L to " ^ cls dst)
       | EPlain (_, PInst (FPlain (Let (_, L, FloatToInt (((Single | Double) as src), Unsigned), _)))) ->
           tally ("unsigned L from " ^ cls src)
       | _ -> ());
      if not ok && List.mem k full_checks then
        inc ("guard " ^ k ^ ": " ^ access_miss x ord eb off op)
  | Terminator (_, ({eb_jump = EJumpPlain (PJump _) | EJumpCmp _ | EJumpLetCmp _; _} as b)) ->
      if not ok then block (terminator ignore rc b);
      tally "other jumps";
      (match b.eb_jump with EJumpPlain (PJump (JGoto t)) ->
           tally "gotos"; (match t with Poll _ -> tally "poll gotos" | To _ -> ())
       | EJumpPlain (PJump (JBranch _)) -> tally "plain branches"
       | EJumpPlain (PJump JUnreachable) -> tally "unreachable" | _ -> ())
  | Terminator (_, {eb_jump = EJumpPlain p; _}) ->
      tally "returns";
      if not ok then (
        let add why = inc ("return: " ^ why) in
        let result = match f.fn_ret with
          | RClass k -> cls k | RVoid -> "void" | RData -> "data"
          | RTuple ks -> String.concat "+" (List.map cls ks) in
        block (match f.fn_ret with RTuple _ -> "tuple return" | RClass P -> "pointer return" | _ -> result ^ " return");
        let source = function
          | Const _ -> "const" | Global _ -> "global"
          | Tmp n ->
              let pm = placement_of x in
              let home = match pm.pm_home n with HReg _ -> "reg" | HSlot _ -> "slot" | HGhost _ -> "ghost" in
              home ^ (match List.assoc_opt n pm.pm_temps with Some k -> cls k | None -> "?") in
        let sources = match p with
          | PReturnValue (_, v, _) | PReturnData v -> [source v]
          | PReturnTyped (_, vs) | PReturnRegisters vs -> List.map source vs
          | PReturnBuffer ws -> List.map (function
              | Wf (_, (SrcVal (_, v) | SrcAddr v | SrcLower v)) -> source v
              | Wf (_, SrcSlot _) -> "slot" | Wf (_, SrcData _) -> "data"
              | Wf (_, SrcAux _) -> "aux" | Wf (_, SrcSnapshot) -> "snapshot") ws
          | PReturnVoid _ -> ["none"] | PJump _ -> assert false in
        inc ("miss " ^ result ^ " <- " ^ String.concat "+" sources);
        if local_objects f <> [] then add "local objects";
        if not (exit_ok x p) then add (match p with
          | PReturnValue (RClass P, _, _) -> "pointer result"
          | PReturnValue (_, _, Buffer _) | PReturnBuffer _ -> "result buffer"
          | PReturnValue (RClass (W | L), Tmp n, _) ->
              (match (placement_of x).pm_home n with
               | HSlot _ -> "spill" | HGhost _ -> "ghost" | HReg _ -> "register class")
          | PReturnValue (RClass k, _, _) -> cls k ^ " result"
          | PReturnVoid _ -> "void protocol"
          | _ -> "aggregate result"))

let classes = ["reporter"; "runtime"; "other module"; "outside"]
let runtime name = String.starts_with ~prefix:"filc_" name

(* A tag cannot distinguish W from L. Check the provider's fixed classes
   and result independently, including when two nonzero tags agree. *)
let widths ks = String.concat "" (List.map cls ks)
let result_class = function
  | RVoid -> "V" | RData -> "B" | RClass k -> cls k | RTuple ks -> "T" ^ widths ks

let providers = Hashtbl.create 512
let () = In_channel.with_open_text provider_file (fun ic ->
  In_channel.input_lines ic |> List.iter (fun line ->
    if line <> "" && line.[0] <> '#' then match String.split_on_char ' ' line with
    | source :: tag :: result :: args :: (_ :: _ as names) ->
        let scope = if String.contains source '/' then source else "" in
        List.iter (fun n -> Hashtbl.add providers (scope,n)
          (tag, result, if args = "-" then "" else args)) names
    | _ -> failwith ("Bad provider row: " ^ line)))

(* SelectRuntime.outside_name quantifies over the original IR. The table
   in SelectLibrary.linked_imports applies even to unselected neighbours. *)
let outside_calls md sy =
  List.concat_map (function IFunc f -> List.concat_map (fun b ->
    List.filter_map (function
      | Call (d, Global n, args) when find_direct n md = None && find_alias n md = None &&
          getter_target sy n = GetExternal n && not (nm_mem n sy.sy_data) && not (is_free_name n) ->
          let tag = Option.map Big_int_Z.string_of_big_int (call_signature d args) in
          Some (name_text n, tag, result_class (result_ret d), widths (List.map arg_class args), generic_capable d args)
      | _ -> None) b.b_insts) f.fn_blocks
    | _ -> []) md

type measurement = {
  counts : (string, int) Hashtbl.t;
  names : (string, unit) Hashtbl.t;
  calls : (string, int) Hashtbl.t;
  definitions : (string, string * string * string) Hashtbl.t;
  outside : (string * string option * string * string * bool) list;
  selected : int; public : int; whole : bool;
  leaves : (int * int * int * string * string) list;
  misses : (string * Kinds.t option) list;
  blocked : (Kinds.t * int) list;
}

let measure index file text =
  let candidates = ref [] and blockers = ref [] and module_blocks = ref [] in
  let stats = Hashtbl.create 128 in
  let exports = Hashtbl.create 128 and pending = Hashtbl.create 128 in
  let package = Hashtbl.create 128 in
  let add k n = Hashtbl.replace stats k (count stats k + n) in
  let inc k = add k 1 in
  let lines decode ls =
    let rejected = ref [] in
    let structural = ref true in
    let with_runtime = ref true in
    List.iter (function
      | Label _ | Dir _ -> ()
      | (Fixed _ | Ins _) as l ->
          inc "instructions";
          let op, rule = decode l in
          if Option.is_some op then inc "decoded";
          (match l, op with
           | Ins ("call", None, [OPlt (LSym name)]), Some (Extra (Report _)) ->
               inc ("reporter: " ^ name); inc "steppable with any helpers"
           | _, Some (Basic (Invoke name)) when not rule ->
               Hashtbl.replace pending name (count pending name + 1);
               if not (runtime name) then with_runtime := false;
               inc "steppable with any helpers"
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
    !structural, (!structural && !with_runtime), List.sort_uniq compare !rejected in
  begin
    let md = Option.get (decode_module (Option.get (reader text ()))) in
    let sy = module_symbols md in
    inc "modules";
    let outputs = List.map (fun piece -> Option.get (piece ())) (module_code_allocated md) in
    (* Only direct calls consult the file in file_decode. Supply the matching
       label alone: the count needs presence, never the numeric destination.
       Scanning millions of SQLite lines for each call would be quadratic. *)
    let labels = Hashtbl.create 128 and public = Hashtbl.create 128 in
    List.iter (List.iter (List.iter (function
      | Label (LSym name) as l -> Hashtbl.replace labels name [l]
      | Dir (DGlobl (LSym name) | DWeak (LSym name)) -> Hashtbl.replace public name ()
      | _ -> ()))) outputs;
    (* The corpus consists of independent test programs. The other sets
       each build a package. Only an exported definition can satisfy a
       call in another module; a weak declaration alone cannot. Include
       compiled data getters, which are functions too. *)
    if index <> 0 then List.iter (List.iter (List.iter (function
      | Dir (DType (LSym name, LSym "function")) when
          Hashtbl.mem public name && Hashtbl.mem labels name -> Hashtbl.replace exports name ()
      | _ -> ()))) outputs;
    let complete = ref true and indirect = ref false in
    let decode l =
      let code = match l with
        | Ins ("call", None, [OSym (ELit (LSym name)) | OPlt (LSym name)]) ->
            Option.value ~default:[] (Hashtbl.find_opt labels name)
        | _ -> [] in
      let op = file_decode code l in
      let rule = match op with
        | None -> false
        | Some (Basic (Invoke name)) -> List.mem name known_helpers
        | Some (Basic (Ordinary i)) -> modeled i
        | Some (Basic (Jump (None, name))) -> Hashtbl.mem labels name
        | Some (Extra (Indirect _)) -> indirect := true; true
        | Some _ -> true in
      (* This includes shared thunks and data getters. Every named call
         without a local target or a runtime contract fails the rule. *)
      if not rule then complete := false;
      op, rule in
    let all_plain = ref true and eligible = ref 0 in
    (* Scoped coverage asks the allocation proof about the whole module.
       That proof accepts more functions than [exclusions] leaves. *)
    let allocates = List.for_all (function IFunc f -> plain_function f | _ -> true) md in
    let functions = ref 0 and entries = Hashtbl.create 128 and retained = ref true in
    let local = ref [] in
    List.iteri (fun i it -> match it with
      | IFunc f ->
          incr functions;
          if index <> 0 && (f.fn_linkage = TAtom "export" || f.fn_linkage = TAtom "weak") then (
            let tag = match Option.get (public_object f) with
              | GenericOnly _ -> "0" | FastAndGeneric (s,_,_,_) -> Big_int_Z.string_of_big_int s in
            Hashtbl.add package (name_text f.fn_name) (tag, result_class f.fn_ret, widths (List.map fst f.fn_params)));
          let name = Printf.sprintf "%s/%s:%d:%s" (List.nth ["corpus";"hello";"zlib";"Lua";"SQLite"] index) file i (name_text f.fn_name) in
          let misses = match family_sites md sy i it with
           | None -> inc "no driver plan"; None
           | Some sites ->
               if List.for_all snd sites then (
                 Hashtbl.add entries f.fn_name f;
                 inc "own items in family");
               let entry, _ = List.hd sites in
               let blocks = Array.of_list (allocated_blocks entry.lowered) in
               let rejected = ref Kinds.empty in
               List.iter (selection inc blocks rejected) sites;
               assert (Kinds.is_empty !rejected = List.for_all snd sites);
               if Kinds.elements !rejected = ["direct call"] then (
                 (* A local symbol can still go through a weak thunk. Count only
                    calls to the implementation, and separate void results. *)
                 let calls = List.filter_map (function
                   | {action0 = Instruction (_, _, _, EPlain (_, PAbi acts)); _}, false ->
                       List.find_map (function AInvoke (t, r, _) -> Some (t, r, acts) | _ -> None) acts
                   | _ -> None) sites in
                 assert (calls <> []);
                 let local_regs = List.filter_map (function
                   | TImplementation _, Registers, acts ->
                       Some (List.exists (function AResult (Registers, ChSlots []) -> false
                         | AResult (Registers, _) -> true | _ -> false) acts)
                   | _ -> None) calls in
                 List.iter (fun _ -> inc "rejected direct calls") calls;
                 List.iter (fun value -> inc (if value then "local register result" else "local void")) local_regs;
                 if List.exists Fun.id local_regs then inc "callers with local result";
                 if List.length local_regs = List.length calls then (
                   inc "all local register ABI";
                   if List.for_all Fun.id local_regs then inc "all local register results"));
               Some !rejected in
          local := (name,misses) :: !local
      | _ -> ()) md;
    let rec pieces items = function
      | [] -> assert (items = [])
      | code :: rest ->
          match items, code with
          | IFunc f :: tail, [ls] ->
              inc "functions";
              let why = exclusions f and lost = dropped f and structural, with_runtime, rejects = lines decode ls in
              if structural then inc "complete with any helpers";
              if with_runtime then inc "complete with runtime";
              if rejects = [] then inc "complete functions";
              if why = [] then (
                inc "plain";
                let pl = Option.get (lower_function sy f) in
                let rc = Option.get (allocated_context sy f pl) in
                let blocks = allocated_blocks pl in
                let proved = ref (lost = []) and sites = ref 0 in
                let group = family inc rc in
                let section = ref "entry" in
                let start = block_label rc.rc_cx (List.hd blocks).eb_label in
                let stop = special_label rc.rc_cx "exc" in
                let getter = getter_symbol rc.rc_cx.cx_name in
                List.iter (function
                  | Label (LSym n) when n = start -> section := "body"
                  | Label (LSym n) when n = stop -> section := "handlers"
                  | Label (LSym n) when n = getter -> section := "getter"
                  | Dir (DSection SText) when !section = "getter" -> section := "generic entry"
                  | Ins _ | Fixed _ -> inc ("machine " ^ !section)
                  | _ -> ()) ls;
                List.iter (fun b ->
                  ignore (terminator inc rc b);
                  incr sites;
                  let direct t tag = redge_moves rc b.eb_label t tag = [] in
                  inc "plain ejump";
                  (match b.eb_jump with
                   | EJumpPlain (PJump (JGoto t)) when direct t "j" -> inc "direct goto"
                   | EJumpPlain (PJump (JBranch (_, t, f))) when direct t "t" && direct f "f" ->
                       inc "direct branch"
                   | EJumpPlain (PReturnValue (RClass (W | L), _, Registers))
                     when not rc.rc_framed && rc.rc_saves = [] -> inc "leaf scalar return"
                   | _ -> proved := false);
                  List.iter (fun ei ->
                  incr sites;
                  inc ("inst " ^ group ei);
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
                  | _ -> proved := false) b.eb_insts) blocks;
                if !proved then candidates := (!sites, List.length md, List.length ls, name_text f.fn_name, file) :: !candidates)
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
              if lost <> [] then (retained := false; inc "lost");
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
    let can_select = !all_plain && !retained && List.for_all (fun (_,ks) -> Option.is_some ks) !local in
    if can_select then module_blocks := (List.fold_left (fun acc (_,ks) -> Kinds.union acc (Option.get ks))
      Kinds.empty !local, !functions) :: !module_blocks;
    (* Start with every passing function. Removing a caller whose target
       is missing preserves every closed subset, including recursive groups.
       The extracted checks then validate the largest remaining witness. *)
    if allocates && !retained then (
      let selected f = Hashtbl.mem entries f.fn_name in
      let rec prune () =
        let rejected = Hashtbl.fold (fun name f acc ->
          if List.for_all (fun b -> List.for_all (stays md selected) b.b_insts) f.fn_blocks
          then acc else name :: acc) entries [] in
        List.iter (Hashtbl.remove entries) rejected;
        if rejected <> [] then prune () in
      prune ();
      assert (closed_calls md selected && family_scope md selected))
    else Hashtbl.clear entries;
    let selected = Hashtbl.length entries in
    let public = Hashtbl.fold (fun _ f n -> if f.fn_linkage = TAtom "export" then n+1 else n) entries 0 in
    let whole = !all_plain && !retained && selected = !functions in
    add "covered entries" selected; add "covered exports" public;
    if whole then (
      let record prefix =
        inc (prefix ^ " modules");
        let key = prefix ^ " functions" in
        Hashtbl.replace stats key (count stats key + !functions) in
      record "covered";
      inc (if !functions = 0 then "covered without functions" else "covered with functions");
      if !complete then (
        record "GIMSO";
        if not !indirect then record "GIMSO no indirect"))
    else blockers := List.rev_append !local !blockers;
    if !all_plain then (inc "plain modules";
      Hashtbl.replace stats "ceiling in plain modules" (count stats "ceiling in plain modules" + !eligible));
    { counts = stats; names = exports; calls = pending; definitions = package;
      outside = outside_calls md sy; selected; public; whole; leaves = !candidates;
      misses = !blockers; blocked = !module_blocks }
  end

let summarize index results =
  let stats = Hashtbl.create 128 and exports = Hashtbl.create 128 in
  let pending = Hashtbl.create 128 and package = Hashtbl.create 128 and imports = ref [] in
  let add k n = Hashtbl.replace stats k (count stats k + n) in
  let inc k = add k 1 in
  List.iter (fun (scope, m) ->
    Hashtbl.iter add m.counts;
    Hashtbl.iter (Hashtbl.replace exports) m.names;
    Hashtbl.iter (fun k n -> Hashtbl.replace pending k (count pending k + n)) m.calls;
    Hashtbl.iter (Hashtbl.add package) m.definitions;
    imports := (scope, m.outside, m.selected, m.public, m.whole) :: !imports;
    candidates := m.leaves @ !candidates;
    blockers := m.misses @ !blockers;
    module_blocks := m.blocked @ !module_blocks) results;
  (* Delay classification until later modules have supplied their exports. *)
  List.iter (fun (scope,calls,selected,public,whole) ->
    let fast = ref true and compatible = ref true in
    List.iter (fun (name,tag,result,args,capable) ->
      inc "outside call sites";
      let rows = if index = 0 then Hashtbl.find_all providers (scope,name) else Hashtbl.find_all package name in
      let rows = if rows = [] then Hashtbl.find_all providers ("",name) else rows in
      let reject reason =
        inc reason; compatible := false;
        inc ("link failure: " ^ reason ^ " " ^ scope ^ " " ^ name) in
      match rows with
      | [] -> reject "missing provider"
      | ["0",ret,fixed] ->
          fast := false;
          if result <> ret || not (String.starts_with ~prefix:fixed args) then reject "generic type mismatch"
          else if not capable then (
            if String.exists (function 'S' | 'D' | 'X' -> true | _ -> false) args then (
              inc "generic float arguments";
              if whole then inc "generic floats in covered");
            reject "generic guard failed")
          else inc "generic compatible"
      | [expected,ret,fixed] ->
          if tag <> Some expected then reject "fast tag mismatch"
          else if result <> ret || args <> fixed then reject "fast type mismatch"
          else inc "fast compatible"
      | _ -> reject "conflicting providers") calls;
    let record prefix =
      add (prefix ^ " entries") selected; add (prefix ^ " exports") public;
      if whole then (inc (prefix ^ " modules"); add (prefix ^ " functions") selected) in
    if !compatible then (record "link-aware"; if !fast then record "fast-only")) !imports;
  Hashtbl.iter (fun name n ->
    let kind = if runtime name then "runtime" else if Hashtbl.mem exports name then "other module" else "outside" in
    Hashtbl.replace stats (kind ^ ": " ^ name) n) pending;
  Hashtbl.iter (fun k n -> Hashtbl.replace total k (count total k + n)) stats;
  stats

(* The extracted indexes keep mutable state. Give each module its own
   process and start the largest inputs first, across package boundaries.
   Only the parent combines definitions and resolves imports. *)
let replay dirs =
  (* Marshal files must come from this executable in a trusted, private
     directory. The Nix check uses only temporary files. Local replays can
     retain module results; provider checks always run against today's rows. *)
  let module Hash = Digest.BLAKE256 in
  let cache = Sys.getenv_opt "GIMSO_CACHE" in
  Option.iter (fun dir ->
    (try Unix.mkdir dir 0o700 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
    let st = Unix.lstat dir in
    if st.st_kind <> Unix.S_DIR || st.st_uid <> Unix.geteuid () || st.st_perm land 0o077 <> 0
    then failwith "GIMSO_CACHE must be a private directory owned by this user") cache;
  let checker = lazy (Hash.file Sys.executable_name) in
  let jobs = List.mapi (fun index dir ->
    Printf.eprintf "Measuring %s\n%!" dir;
    Sys.readdir dir |> Array.to_list |> List.filter_map (fun file ->
      if Filename.check_suffix file ".terms" then
        Some ((Unix.stat (Filename.concat dir file)).st_size, index, dir, file)
      else None)) dirs |> List.concat |> List.sort (fun a b -> compare b a) in
  let results = Array.make (List.length dirs) [] in
  let read index scope path =
    let result = In_channel.with_open_bin path Marshal.from_channel in
    results.(index) <- (scope, result) :: results.(index) in
  let active = Hashtbl.create 4 in
  (* A bad input must not leave a long SQLite check running in the background. *)
  let parent = Unix.getpid () in
  at_exit (fun () -> if Unix.getpid () = parent then
    Hashtbl.iter (fun pid (_, _, path, _) ->
      Unix.kill pid Sys.sigkill;
      ignore (Unix.waitpid [] pid);
      Sys.remove path) active);
  let collect () =
    let pid, status = Unix.wait () in
    let index, scope, path, target = Hashtbl.find active pid in
    Hashtbl.remove active pid;
    if status <> Unix.WEXITED 0 then (Sys.remove path; failwith ("Failed measuring " ^ scope));
    read index scope path;
    match target with None -> Sys.remove path | Some dest -> Sys.rename path dest in
  let hits = ref 0 in
  List.iter (fun (_, index, dir, file) ->
    let scope = if index <> 0 then file else
      let path = In_channel.with_open_text (Filename.concat dir (Filename.chop_extension file ^ ".source"))
        (fun ic -> String.trim (In_channel.input_all ic)) in
      Filename.concat (Filename.basename (Filename.dirname path)) (Filename.basename path) in
    let text = In_channel.with_open_bin (Filename.concat dir file) In_channel.input_all in
    let target = Option.map (fun root ->
      let key = Lazy.force checker ^ Hash.string text ^ string_of_int index ^ ":" ^ file in
      Filename.concat root (Hash.to_hex (Hash.string key))) cache in
    match target with
    | Some path when Sys.file_exists path -> incr hits; read index scope path
    | _ ->
        if Hashtbl.length active = 4 then collect ();
        let path = Filename.temp_file ?temp_dir:cache "gimso" ".result" in
        match Unix.fork () with
        | 0 ->
            let result = measure index file text in
            Out_channel.with_open_bin path (fun oc -> Marshal.to_channel oc result []);
            Unix._exit 0
        | pid -> Hashtbl.add active pid (index, scope, path, target)) jobs;
  while Hashtbl.length active > 0 do collect () done;
  if Option.is_some cache then Printf.eprintf "Reused %d of %d modules\n%!" !hits (List.length jobs);
  List.mapi summarize (Array.to_list results)

let () =
  let sets = replay (List.tl (Array.to_list Sys.argv)) @ [total] in
  let row k = Printf.printf "%-32s" k;
    List.iter (fun t -> Printf.printf " %10d" (count t k)) sets; print_newline () in
  print_endline "Steppable counts instruction rules, assuming mapped operands and linked data.";
  print_endline "Reporters halt. Named audit and selection helpers can return or stop under their contracts.";
  print_endline "The runtime and any helpers rows assume additional contracts for those calls.";
  print_endline "Complete functions include getters and generic entries, regardless of reachability.";
  Printf.printf "%-32s %10s %10s %10s %10s %10s %10s\n" "" "corpus" "hello" "zlib" "Lua" "SQLite" "total";
  List.iter row ["modules"; "functions"; "plain"; "plain modules"];
  print_endline "Covered entries satisfy SelectFamilies.covered_at. Allocation and retained reads still cover the whole module.";
  print_endline "Direct calls include their local targets. A raw call requires every local function. Runtime contracts remain assumptions.";
  List.iter row ["covered entries"; "covered exports"];
  print_endline "Covered modules pass at every entry. The GIMSO module rows additionally require every emitted piece to step and no known outside calls.";
  print_endline "Indirect targets are unknown. The no indirect rows exclude even generic adapters.";
  List.iter row ["covered modules"; "covered with functions"; "covered without functions"; "covered functions";
    "GIMSO modules"; "GIMSO functions"; "GIMSO no indirect modules"; "GIMSO no indirect functions"];
  print_endline "Fast-only and link-aware rows check every direct outside call in the module, even for one covered entry.";
  print_endline "Link-aware also accepts generic-capable calls to zero-tag providers. Cross-file proofs still require fast calls.";
  print_endline "Package definitions and expected library and test headers check ABI compatibility, not linked execution or runtime promises.";
  List.iter row ["fast-only entries"; "link-aware entries"; "fast-only exports"; "link-aware exports";
    "fast-only modules"; "link-aware modules"; "fast-only functions"; "link-aware functions";
    "outside call sites"; "fast compatible"; "generic compatible"; "missing provider"; "conflicting providers";
    "fast tag mismatch"; "fast type mismatch"; "generic type mismatch"; "generic guard failed";
    "generic float arguments"; "generic floats in covered"];
  Hashtbl.to_seq_keys total |> Seq.filter (String.starts_with ~prefix:"link failure: ")
  |> List.of_seq |> List.sort String.compare |> List.iter row;
  print_endline "Per-function and per-site counts are not a theorem. Functions without plans have no sites.";
  List.iter row ["own items in family"; "no driver plan"];
  print_endline "In functions blocked only by direct calls, local calls target a same-module implementation.";
  List.iter row ["rejected direct calls"; "local register result"; "local void"];
  print_endline "These caller counts distinguish any local result from all calls using the local register ABI, with or without void.";
  List.iter row ["callers with local result"; "all local register ABI"; "all local register results"];
  let sites kind = row ("accepted " ^ kind); row ("excluded " ^ kind) in
  List.iter sites ["entries"; "private entries"; "returns"; "block entries"; "other jumps";
    "gotos"; "poll gotos"; "plain branches"; "unreachable";
    "unsigned L to S"; "unsigned L to D"; "unsigned L from S"; "unsigned L from D"];
  List.iter row ["plain einst"; "plain integer tmp copies"; "coalesced copies"; "register W"; "register L";
    "slot copies"; "immediate copies"; "variable shifts"; "plain ejump"; "direct goto"; "direct branch";
    "leaf scalar return"];
  List.iter (fun r -> row r; row ("only " ^ r)) reasons;
  List.iter row (["either call"; "only calls"; "any Global"] @ patterns @
    ["lost"; "instructions"; "decoded"; "steppable"; "complete functions";
     "complete with runtime"; "steppable with any helpers"; "complete with any helpers";
     "call sym local"; "call sym helper"; "call sym neither";
     "plain+reads"; "implementation only"; "ceiling"; "ceiling in plain modules"]);
  let ranked prefix t = Hashtbl.to_seq_keys t |> Seq.filter (String.starts_with ~prefix)
    |> List.of_seq |> List.sort (fun a b -> compare (count t b, a) (count t a, b)) in
  let top prefix t = List.take 5 (ranked prefix t) in
  let histogram prefix expected =
    let keys = ranked prefix total in
    List.iter row keys;
    Option.iter (fun key -> List.iter (fun t ->
      assert (List.fold_left (fun n k -> n + count t k) 0 keys = count t key)) sets) expected in
  print_endline "\nA rejected site can fail several guards.";
  histogram "entry: " None; histogram "return: " None;
  histogram "copy: " None;
  print_endline "\nRejected Flight copies and additions by lower operand:";
  List.iter (fun op -> histogram ("rejected lower: " ^ op ^ " ") (Some ("excluded op flight " ^ op))) ["copy"; "add"];
  print_endline "\nEach rejected full-check scalar access appears once, under the first failed pattern or guard.";
  List.iter (fun k -> histogram ("guard " ^ k ^ ": ") (Some ("excluded op " ^ k))) full_checks;
  print_endline "\nEach missed return appears once by result and source. Register and slot suffixes give the temporary's declared class.";
  histogram "miss " (Some "excluded returns");
  print_endline "\nZero-line sites by kind:";
  List.iter (fun key -> row key; row ("accepted " ^ key)) (ranked "zero lines: " total);
  row "erased P to L in same register";
  print_endline "\nSelection by instruction family:";
  List.iter (fun k -> sites k) (List.sort_uniq compare (List.concat_map (fun prefix ->
    List.map (fun k -> String.sub k (String.length prefix) (String.length k - String.length prefix))
      (ranked (prefix ^ "op ") total)) ["accepted "; "excluded "]));
  print_endline "\nPlain functions: one inst per einst and one jump per ejump. Moves include polls.";
  histogram "inst " (Some "plain einst"); histogram "jump " (Some "plain ejump"); row "poll edges";
  print_endline "\nOperand shapes (R register, S slot, I immediate, G global; inputs > result):";
  histogram "shape " None;
  print_endline "\nFlight add RI>R with the address operand's lower, by lower transfer and address instruction:";
  histogram "flight " None;
  print_endline "\nABI actions, argument/result words and machine instructions by section:";
  List.iter (fun p -> histogram p None) ["action "; "word "; "machine "];
  print_endline "\nSmallest copy/branch/leaf return candidates (sites, module items, lines, name, file):";
  List.sort compare !candidates |> List.take 10 |> List.iter (fun (sites, items, lines, name, file) ->
    Printf.printf "%d %d %d %s %s\n" sites items lines name file);
  List.iter row (ranked "reject " total);
  List.iter row (ranked "no rule " total);
  List.iter row (top "blocked " total);
  print_endline "\nReporters and calls outside the named contracts (distinct names per class):";
  List.iter (fun kind ->
    List.iter (fun t ->
      let keys = ranked (kind ^ ": ") t in
      Hashtbl.replace t (kind ^ " names") (List.length keys);
      Hashtbl.replace t (kind ^ " calls") (List.fold_left (fun n k -> n + count t k) 0 keys)) sets;
    row (kind ^ " calls"); row (kind ^ " names")) classes;
  List.iter (fun kind -> List.iter (fun key -> Printf.printf "%10d  %s\n" (count total key) key)
    (ranked (kind ^ ": ") total)) classes;
  report_blockers ()
