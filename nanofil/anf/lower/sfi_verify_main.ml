(* Standalone x86-64 SFI verifier CLI wrapping the Rocq-proved
   [AnfSfiValid.sfi_valid] checker (theorem [AnfSfiSound.anf_sfi_sound]).

   Usage:
     anf-sfi-verify FILE.s

   The AT&T assembly parser translates every internal function and
   .data.rel.ro dispatch table into [Anf_sfi.sfi_prog], mapping any
   unrecognized opcode, register, addressing mode, or directive to
   [Anf_sfi.IBad] (or immediate rejection). Function frame/root/arity
   headers are inferred purely as untrusted hints; the sole acceptance
   gate is the Rocq-extracted [Anf_sfi.sfi_valid]. *)

open Anf_sfi

let z_of_int = Big_int_Z.big_int_of_int
let z_of_string = Big_int_Z.big_int_of_string
let int_of_z = Big_int_Z.int_of_big_int

let trim = String.trim

let starts_with ~prefix s =
  let lp = String.length prefix in
  String.length s >= lp && String.sub s 0 lp = prefix

let ends_with ~suffix s =
  let ls = String.length suffix and n = String.length s in
  n >= ls && String.sub s (n - ls) ls = suffix

(* Split operand list respecting parentheses, e.g. "4(%r14,%rdx,2), %eax". *)
let split_operands s =
  let n = String.length s in
  let buf = Buffer.create 32 in
  let acc = ref [] in
  let depth = ref 0 in
  for i = 0 to n - 1 do
    let c = s.[i] in
    if c = '(' then (incr depth; Buffer.add_char buf c)
    else if c = ')' then (decr depth; Buffer.add_char buf c)
    else if c = ',' && !depth = 0 then (
      acc := trim (Buffer.contents buf) :: !acc;
      Buffer.clear buf
    ) else
      Buffer.add_char buf c
  done;
  let last = trim (Buffer.contents buf) in
  if last <> "" then acc := last :: !acc;
  List.rev !acc

let parse_reg32 = function
  | "%eax"  -> Some RAx | "%ebx"  -> Some RBx | "%ecx"  -> Some RCx
  | "%edx"  -> Some RDx | "%esi"  -> Some RSi | "%edi"  -> Some RDi
  | "%ebp"  -> Some RBp | "%esp"  -> Some RSp | "%r8d"  -> Some R8
  | "%r9d"  -> Some R9  | "%r10d" -> Some R10 | "%r11d" -> Some R11
  | "%r12d" -> Some R12 | "%r13d" -> Some R13 | "%r14d" -> Some R14
  | "%r15d" -> Some R15 | _ -> None

let parse_reg64 = function
  | "%rax" -> Some RAx | "%rbx" -> Some RBx | "%rcx" -> Some RCx
  | "%rdx" -> Some RDx | "%rsi" -> Some RSi | "%rdi" -> Some RDi
  | "%rbp" -> Some RBp | "%rsp" -> Some RSp | "%r8"  -> Some R8
  | "%r9"  -> Some R9  | "%r10" -> Some R10 | "%r11" -> Some R11
  | "%r12" -> Some R12 | "%r13" -> Some R13 | "%r14" -> Some R14
  | "%r15" -> Some R15 | _ -> None

let parse_z_opt s =
  let s = trim s in
  if s = "" then None
  else
    let i0 = if s.[0] = '-' then 1 else 0 in
    let ok = ref (i0 < String.length s) in
    for i = i0 to String.length s - 1 do
      if s.[i] < '0' || s.[i] > '9' then ok := false
    done;
    if !ok then Some (z_of_string s) else None

let parse_imm s =
  if starts_with ~prefix:"$" s then
    parse_z_opt (String.sub s 1 (String.length s - 1))
  else None

let parse_ir s =
  match parse_imm s with
  | Some k -> Some (IRImm k)
  | None ->
      match parse_reg32 s with
      | Some r -> Some (IRReg r)
      | None -> None

(* Parse memory operand:
     [disp](%rsp)           -> `Stack disp
     [disp](%r15)           -> `Root disp
     [disp](%r14,%idx64,2)  -> `Arena (disp, idx) *)
let parse_mem s =
  let s = trim s in
  match String.index_opt s '(' with
  | None -> None
  | Some lp ->
      if not (ends_with ~suffix:")" s) then None
      else
        let disp_s = String.sub s 0 lp in
        let disp_opt =
          if disp_s = "" then Some (z_of_int 0) else parse_z_opt disp_s
        in
        let inner = String.sub s (lp + 1) (String.length s - lp - 2) in
        match disp_opt with
        | None -> None
        | Some disp ->
            let parts = List.map trim (String.split_on_char ',' inner) in
            match parts with
            | [ "%rsp" ] -> Some (`Stack disp)
            | [ "%r15" ] -> Some (`Root disp)
            | [ "%r14"; idx_s; "2" ] ->
                (match parse_reg64 idx_s with
                 | Some idx -> Some (`Arena (disp, idx))
                 | None -> None)
            | _ -> None

let parse_op32 s =
  match parse_imm s with
  | Some k -> Some (O32Imm k)
  | None ->
      match parse_reg32 s with
      | Some r -> Some (O32Reg r)
      | None ->
          match parse_mem s with
          | Some (`Stack off) -> Some (O32Stack off)
          | Some (`Root off) -> Some (O32Root off)
          | Some (`Arena (disp, idx)) -> Some (O32Arena (disp, idx))
          | None -> None

let parse_cond = function
  | "e" | "z" -> Some CE
  | "ne" | "nz" -> Some CNE
  | "l" -> Some CL
  | "le" -> Some CLE
  | "g" -> Some CG
  | "ge" -> Some CGE
  | "b" -> Some CB
  | "be" -> Some CBE
  | "a" -> Some CA
  | "ae" -> Some CAE
  | _ -> None

let parse_alu32 = function
  | "addl" -> Some AluAdd
  | "subl" -> Some AluSub
  | "imull" -> Some AluMul
  | "andl" -> Some AluAnd
  | "orl" -> Some AluOr
  | "xorl" -> Some AluXor
  | "shll" -> Some AluShl
  | "shrl" -> Some AluShr
  | _ -> None

let strip_comment line =
  match String.index_opt line '#' with
  | Some i -> String.sub line 0 i
  | None -> line

let split_opcode_rest line =
  let s = trim line in
  let n = String.length s in
  let rec find_ws i =
    if i >= n then n
    else if s.[i] = ' ' || s.[i] = '\t' then i
    else find_ws (i + 1)
  in
  let i = find_ws 0 in
  let op = String.sub s 0 i in
  let rest = if i < n then trim (String.sub s i (n - i)) else "" in
  (op, rest)

(* Parse one AT&T instruction line inside a sandboxed function.
   Any unrecognized or disallowed instruction maps to IBad. *)
let parse_ins lbl_to_pc line =
  let op, rest = split_opcode_rest line in
  let ops = if rest = "" then [] else split_operands rest in
  match op, ops with
  | ("ret" | "retq"), [] -> IRet
  | "ud2", [] -> IUd2
  | "movl", [ src_s; dst_s ] ->
      (match parse_reg32 dst_s, parse_op32 src_s with
       | Some dst, Some src -> IMov32 (src, dst)
       | None, _ ->
           (match parse_ir src_s, parse_mem dst_s with
            | Some src, Some (`Stack off) -> IStoreStack32 (src, off)
            | Some src, Some (`Root off) -> IStoreRoot32 (src, off)
            | Some src, Some (`Arena (disp, idx)) -> IStoreArena32 (src, disp, idx)
            | _ -> IBad)
       | _ -> IBad)
  | "leal", [ src_s; dst_s ] ->
      let src_compact = String.concat "" (String.split_on_char ' ' src_s) in
      (match src_compact, parse_reg32 dst_s with
       | "(%r12,%r12)", Some dst -> ILea32DoubleR12 dst
       | _ -> IBad)
  | "imull", [ imm_s; src_s; dst_s ] ->
      (match parse_imm imm_s, parse_reg32 src_s, parse_reg32 dst_s with
       | Some k, Some src, Some dst -> IImul32Imm (k, src, dst)
       | _ -> IBad)
  | "negl", [ dst_s ] ->
      (match parse_reg32 dst_s with
       | Some dst -> INeg32 dst
       | None -> IBad)
  | "movzbl", [ "%al"; dst_s ] ->
      (match parse_reg32 dst_s with
       | Some dst -> IMovzblAl dst
       | None -> IBad)
  | "cmpl", [ rhs_s; lhs_s ] ->
      (match parse_op32 rhs_s, parse_op32 lhs_s with
       | Some rhs, Some lhs -> ICmp32 (rhs, lhs)
       | _ -> IBad)
  | "testl", [ rhs_s; lhs_s ] ->
      (match parse_ir rhs_s, parse_ir lhs_s with
       | Some rhs, Some lhs -> ITest32 (rhs, lhs)
       | _ -> IBad)
  | "subq", [ imm_s; "%rsp" ] ->
      (match parse_imm imm_s with
       | Some n -> ISubRsp n
       | None -> IBad)
  | "addq", [ imm_s; "%rsp" ] ->
      (match parse_imm imm_s with
       | Some n -> IAddRsp n
       | None -> IBad)
  | "cmpq", [ "anf_stack_limit(%rip)"; "%rsp" ] -> ICmpStackLimit
  | "cmpq", [ "anf_roots_limit(%rip)"; "%rax" ] -> ICmpRootsLimit
  | "addq", [ imm_s; "%r15" ] ->
      (match parse_imm imm_s with
       | Some n -> IAddR15 n
       | None -> IBad)
  | "subq", [ imm_s; "%r15" ] ->
      (match parse_imm imm_s with
       | Some n -> ISubR15 n
       | None -> IBad)
  | "movq", [ "%r14"; "%rdi" ] -> IMovR14Rdi
  | "movq", [ "%r15"; "%rsi" ] -> IMovR15Rsi
  | "movq", [ mem_s; "%rbp" ] ->
      let m = String.concat "" (String.split_on_char ' ' mem_s) in
      if m = "(%rbp,%rax,4)" then ILoadTableInd else IBad
  | "leaq", [ src_s; dst_s ] ->
      (match parse_mem src_s, dst_s with
       | Some (`Root off), "%rax" -> ILeaRoot (off, RAx)
       | Some (`Root off), "%rsi" -> ILeaRoot (off, RSi)
       | _ ->
           if dst_s = "%rbp" && ends_with ~suffix:"(%rip)" src_s then
             let tbl = String.sub src_s 0 (String.length src_s - 6) in
             ILeaTable tbl
           else IBad)
  | "jmp", [ tgt ] ->
      if tgt = "*%rbp" then ITailInd
      else if tgt = "anf_trap" then IJmp TTrap
      else if starts_with ~prefix:"*" tgt then IBad
      else
        (match Hashtbl.find_opt lbl_to_pc tgt with
         | Some pc -> IJmp (TLocal pc)
         | None ->
             if starts_with ~prefix:"." tgt then IBad
             else ITailDirect tgt)
  | "call", [ tgt ] ->
      if tgt = "*%rbp" then ICallInd
      else if starts_with ~prefix:"*" tgt then IBad
      else if ends_with ~suffix:"@PLT" tgt then
        ICallRt (String.sub tgt 0 (String.length tgt - 4))
      else if starts_with ~prefix:"." tgt then IBad
      else ICallDirect tgt
  | _, [ dst_s ] when starts_with ~prefix:"set" op && dst_s = "%al" ->
      let cc_s = String.sub op 3 (String.length op - 3) in
      (match parse_cond cc_s with
       | Some cc -> ISetccAl cc
       | None -> IBad)
  | _, [ tgt ] when String.length op >= 2 && op.[0] = 'j' ->
      let cc_s = String.sub op 1 (String.length op - 1) in
      (match parse_cond cc_s with
       | None -> IBad
       | Some cc ->
           if tgt = "anf_trap" then IJcc (cc, TTrap)
           else
             match Hashtbl.find_opt lbl_to_pc tgt with
             | Some pc -> IJcc (cc, TLocal pc)
             | None -> IBad)
  | _, [ src_s; dst_s ] ->
      (match parse_alu32 op, parse_op32 src_s, parse_reg32 dst_s with
       | Some alu, Some src, Some dst -> IAlu32 (alu, src, dst)
       | _ -> IBad)
  | _ -> IBad

(* Allowlisted C runtime helpers callable from inside the SFI island.
   anf_native_enter and anf_lower_pool are deliberately excluded: only
   the C entry stubs may invoke them. *)
let runtime_allowlist : rt_entry list =
  let mk rt_collects rt_sym = { rt_sym; rt_collects } in
  List.map (mk true) [
    "anf_lower_reserve";
    "anf_p_str_cons";
    "anf_p_str_tail";
    "anf_p_substring";
    "anf_p_str_append";
    "anf_p_str_concat";
    "anf_p_str_of_list";
    "anf_p_str_of_rev";
    "anf_p_list_of_str";
  ] @
  List.map (mk false) [
    "anf_p_abs";
    "anf_p_add";
    "anf_p_cmp";
    "anf_p_div";
    "anf_p_even";
    "anf_p_half";
    "anf_p_land";
    "anf_p_list_length";
    "anf_p_lor";
    "anf_p_lowbyte";
    "anf_p_lxor";
    "anf_p_max";
    "anf_p_max0";
    "anf_p_min";
    "anf_p_mod";
    "anf_p_mul";
    "anf_p_neg";
    "anf_p_odd";
    "anf_p_pow";
    "anf_p_pred";
    "anf_p_pred0";
    "anf_p_pred1";
    "anf_p_quot";
    "anf_p_rem";
    "anf_p_shiftl";
    "anf_p_shiftr";
    "anf_p_str_compare";
    "anf_p_str_eqb";
    "anf_p_str_hash";
    "anf_p_str_head";
    "anf_p_str_length";
    "anf_p_sub";
    "anf_p_sub0";
    "anf_p_sub1";
    "anf_p_succ";
    "anf_p_testbit";
    "anf_p_xI";
    "anf_p_xO";
    "anf_p_zpos";
  ]

let is_c_entry_stub name =
  name = "anf_main" ||
  (starts_with ~prefix:"anf_apply" name &&
   let suf = String.sub name 9 (String.length name - 9) in
   match int_of_string_opt suf with Some n -> n >= 1 && n <= 16 | None -> false)

type raw_func = {
  rf_name : string;
  rf_lines : string list; (* raw instruction & label lines in order *)
}

type section = SNone | SText | SRelro | SRodata | SBss | SNote

let parse_asm_file path =
  let ic = open_in path in
  let sec = ref SNone in
  let cur_fn : string option ref = ref None in
  let cur_lines : string list ref = ref [] in
  let raw_funcs : raw_func list ref = ref [] in
  let trap_lines : string list ref = ref [] in
  let stub_names : string list ref = ref [] in
  let globls : (string, unit) Hashtbl.t = Hashtbl.create 16 in
  let cur_tbl : (string * int) option ref = ref None in
  let cur_entries : string list ref = ref [] in
  let tables : sfi_table list ref = ref [] in
  let line_no = ref 0 in
  let parse_err msg =
    Printf.eprintf "anf-sfi-verify: %s:%d: %s\n%!" path !line_no msg;
    close_in ic;
    exit 1
  in
  let flush_fn () =
    match !cur_fn with
    | None -> ()
    | Some nm ->
        let lines = List.rev !cur_lines in
        cur_fn := None;
        cur_lines := [];
        if nm = "anf_trap" then trap_lines := lines
        else if is_c_entry_stub nm then stub_names := nm :: !stub_names
        else raw_funcs := { rf_name = nm; rf_lines = lines } :: !raw_funcs
  in
  let flush_tbl () =
    match !cur_tbl with
    | None -> ()
    | Some (nm, ar) ->
        tables := { st_name = nm; st_arity = ar; st_entries = List.rev !cur_entries } :: !tables;
        cur_tbl := None;
        cur_entries := []
  in
  (try
     while true do
       let raw = input_line ic in
       incr line_no;
       let s = trim (strip_comment raw) in
       if s = "" then ()
       else if s = ".text" then (flush_tbl (); sec := SText)
       else if starts_with ~prefix:".section .data.rel.ro" s then (flush_fn (); flush_tbl (); sec := SRelro)
       else if s = ".rodata" || starts_with ~prefix:".section .rodata" s then (flush_fn (); flush_tbl (); sec := SRodata)
       else if s = ".bss" || starts_with ~prefix:".section .bss" s then (flush_fn (); flush_tbl (); sec := SBss)
       else if starts_with ~prefix:".section .note.GNU-stack" s then (flush_fn (); flush_tbl (); sec := SNote)
       else if starts_with ~prefix:".section " s then
         parse_err ("unexpected section directive: " ^ s)
       else
         match !sec with
         | SText ->
             if starts_with ~prefix:".p2align " s then ()
             else if starts_with ~prefix:".globl " s then (
               let sym = trim (String.sub s 7 (String.length s - 7)) in
               if not (is_c_entry_stub sym) then
                 parse_err ("disallowed .globl symbol in .text: " ^ sym);
               Hashtbl.replace globls sym ()
             )
             else if starts_with ~prefix:".type " s then ()
             else if starts_with ~prefix:".size " s then flush_fn ()
             else if ends_with ~suffix:":" s then (
               let lbl = String.sub s 0 (String.length s - 1) in
               if starts_with ~prefix:"." lbl then (
                 match !cur_fn with
                 | None -> parse_err ("local label outside function: " ^ lbl)
                 | Some _ -> cur_lines := s :: !cur_lines
               ) else (
                 flush_fn ();
                 cur_fn := Some lbl
               )
             ) else if starts_with ~prefix:"." s then
               parse_err ("disallowed directive in .text: " ^ s)
             else (
               match !cur_fn with
               | None -> parse_err ("instruction outside function: " ^ s)
               | Some _ -> cur_lines := s :: !cur_lines
             )
         | SRelro ->
             if starts_with ~prefix:".p2align " s then ()
             else if ends_with ~suffix:":" s then (
               flush_tbl ();
               let lbl = String.sub s 0 (String.length s - 1) in
               if starts_with ~prefix:"anf_fns" lbl then
                 let suf = String.sub lbl 7 (String.length lbl - 7) in
                 match int_of_string_opt suf with
                 | Some ar -> cur_tbl := Some (lbl, ar)
                 | None -> parse_err ("bad dispatch table name: " ^ lbl)
               else
                 parse_err ("unexpected symbol in .data.rel.ro: " ^ lbl)
             ) else if starts_with ~prefix:".quad " s then (
               match !cur_tbl with
               | None -> parse_err ".quad outside dispatch table"
               | Some _ ->
                   let sym = trim (String.sub s 6 (String.length s - 6)) in
                   cur_entries := sym :: !cur_entries
             ) else
               parse_err ("unexpected line in .data.rel.ro: " ^ s)
         | SBss ->
             if starts_with ~prefix:".p2align " s then ()
             else if s = "anf_stack_limit:" || s = "anf_roots_limit:" then ()
             else if s = ".zero 8" then ()
             else parse_err ("unexpected line in .bss: " ^ s)
         | SRodata | SNote -> ()
         | SNone ->
             parse_err ("content before any section directive: " ^ s)
     done
   with End_of_file -> ());
  close_in ic;
  flush_fn ();
  flush_tbl ();
  (* Verify anf_trap is strictly [ud2]. *)
  if !trap_lines <> [ "ud2" ] then (
    Printf.eprintf "anf-sfi-verify: anf_trap must contain strictly [ud2]\n%!";
    exit 1
  );
  (List.rev !raw_funcs, List.rev !tables, List.rev !stub_names)

(* Convert raw function lines into instruction array, resolving local labels. *)
let assemble_raw_func (rf : raw_func) =
  let lbl_to_pc = Hashtbl.create 64 in
  let pc = ref 0 in
  List.iter (fun line ->
    if ends_with ~suffix:":" line then (
      let lbl = String.sub line 0 (String.length line - 1) in
      Hashtbl.replace lbl_to_pc lbl !pc
    ) else
      incr pc
  ) rf.rf_lines;
  let insns = ref [] in
  List.iter (fun line ->
    if not (ends_with ~suffix:":" line) then
      insns := parse_ins lbl_to_pc line :: !insns
  ) rf.rf_lines;
  (rf.rf_name, Array.of_list (List.rev !insns))

(* Untrusted hint inference for sf_frame, sf_roots, sf_arity.
   All inferred headers are checked unconditionally by Anf_sfi.sfi_valid. *)
let arg_reg_bit = function
  | RDi -> 1 lsl 0
  | RSi -> 1 lsl 1
  | RDx -> 1 lsl 2
  | RCx -> 1 lsl 3
  | R8  -> 1 lsl 4
  | R9  -> 1 lsl 5
  | _   -> 0

let arity_mask ar =
  let n = min ar 6 in
  (1 lsl n) - 1

let op32_use_mask = function
  | O32Reg r -> arg_reg_bit r
  | O32Arena (_, idx) -> arg_reg_bit idx
  | _ -> 0

let ir_use_mask = function
  | IRReg r -> arg_reg_bit r
  | IRImm _ -> 0

let infer_frame (code : sfi_ins array) : int =
  let fr = ref 0 in
  let found = ref false in
  for i = 0 to Array.length code - 1 do
    if not !found then
      match code.(i) with
      | ISubRsp n -> fr := int_of_z n; found := true
      | _ -> ()
  done;
  !fr

let infer_roots (code : sfi_ins array) : int =
  let r = ref 0 in
  let n = Array.length code in
  for i = 0 to n - 1 do
    match code.(i) with
    | ILeaRoot (off, RAx) when i + 1 < n && code.(i + 1) = ICmpRootsLimit ->
        let v = int_of_z off / 4 in
        if v > !r then r := v
    | ILeaRoot (off, RSi) ->
        let v = int_of_z off / 4 in
        if v > !r then r := v
    | IStoreRoot32 (_, off) ->
        let v = (int_of_z off + 4) / 4 in
        if v > !r then r := v
    | IMov32 (O32Root off, _) | IAlu32 (_, O32Root off, _) ->
        let v = (int_of_z off + 4) / 4 in
        if v > !r then r := v
    | IAddR15 k ->
        let v = int_of_z k / 4 in
        if v > !r then r := v
    | _ -> ()
  done;
  !r

(* Backward live-in computation for the 6 argument registers at PC 0. *)
let live_in_arg_mask (arity_of : string -> int) (tbl_arity : (string, int) Hashtbl.t)
                     (code : sfi_ins array) : int =
  let n = Array.length code in
  if n = 0 then 0
  else
    let live = Array.make n 0 in
    let changed = ref true in
    (* Also track rough table arity for indirect calls/tails. *)
    let last_tbl_ar = ref 0 in
    for i = 0 to n - 1 do
      match code.(i) with
      | ILeaTable tbl ->
          (match Hashtbl.find_opt tbl_arity tbl with Some a -> last_tbl_ar := a | None -> ())
      | _ -> ()
    done;
    let ins_use_def i =
      match code.(i) with
      | IMov32 (src, dst) -> (op32_use_mask src, arg_reg_bit dst)
      | ILea32DoubleR12 dst -> (0, arg_reg_bit dst)
      | IAlu32 (_, src, dst) -> (op32_use_mask src lor arg_reg_bit dst, arg_reg_bit dst)
      | IImul32Imm (_, src, dst) -> (arg_reg_bit src, arg_reg_bit dst)
      | INeg32 dst -> (arg_reg_bit dst, arg_reg_bit dst)
      | ISetccAl _ -> (0, 0)
      | IMovzblAl dst -> (0, arg_reg_bit dst)
      | IStoreStack32 (src, _) | IStoreRoot32 (src, _) -> (ir_use_mask src, 0)
      | IStoreArena32 (src, _, idx) -> (ir_use_mask src lor arg_reg_bit idx, 0)
      | ICmp32 (rhs, lhs) -> (op32_use_mask rhs lor op32_use_mask lhs, 0)
      | ITest32 (rhs, lhs) -> (ir_use_mask rhs lor ir_use_mask lhs, 0)
      | IMovR14Rdi -> (0, arg_reg_bit RDi)
      | IMovR15Rsi -> (0, arg_reg_bit RSi)
      | ILeaRoot (_, dst) -> (0, arg_reg_bit dst)
      | ICallDirect fn | ITailDirect fn ->
          (arity_mask (arity_of fn), arity_mask 6)
      | ICallInd | ITailInd ->
          (arity_mask !last_tbl_ar, arity_mask 6)
      | ICallRt _ -> (arg_reg_bit RDi lor arg_reg_bit RSi, arity_mask 6)
      | _ -> (0, 0)
    in
    let succs i =
      match code.(i) with
      | IJmp (TLocal t) -> [ t ]
      | IJmp TTrap | ITailDirect _ | ITailInd | IRet | IUd2 | IBad -> []
      | IJcc (_, TLocal t) -> if i + 1 < n then [ t; i + 1 ] else [ t ]
      | _ -> if i + 1 < n then [ i + 1 ] else []
    in
    while !changed do
      changed := false;
      for i = n - 1 downto 0 do
        let out_m = List.fold_left (fun acc s ->
          if s >= 0 && s < n then acc lor live.(s) else acc
        ) 0 (succs i) in
        let use_m, def_m = ins_use_def i in
        let in_m = use_m lor (out_m land lnot def_m) in
        if in_m <> live.(i) then (live.(i) <- in_m; changed := true)
      done
    done;
    live.(0)

let mask_to_arity m =
  let a = ref 0 in
  for i = 0 to 5 do
    if (m land (1 lsl i)) <> 0 then a := i + 1
  done;
  !a

let infer_stack_arity frame (code : sfi_ins array) =
  let a = ref 0 in
  let check_off off =
    let o = int_of_z off in
    if o >= frame + 8 then
      let slot = (o - (frame + 8)) / 8 in
      let ar = 6 + slot + 1 in
      if ar > !a then a := ar
  in
  for i = 0 to Array.length code - 1 do
    match code.(i) with
    | IMov32 (O32Stack off, _) | IAlu32 (_, O32Stack off, _) -> check_off off
    | ICmp32 (O32Stack off, _) -> check_off off
    | ICmp32 (_, O32Stack off) -> check_off off
    | _ -> ()
  done;
  !a

let build_sfi_prog raw_funcs tables =
  let assembled = List.map assemble_raw_func raw_funcs in
  let tbl_arity = Hashtbl.create 16 in
  let pinned_arity = Hashtbl.create (List.length assembled * 2) in
  let fn_arity = Hashtbl.create (List.length assembled * 2) in
  (* anf_main enters anf_run with 0 arguments and 0 outgoing stack bytes. *)
  Hashtbl.replace pinned_arity "anf_run" ();
  Hashtbl.replace fn_arity "anf_run" 0;
  List.iter (fun t ->
    Hashtbl.replace tbl_arity t.st_name t.st_arity;
    List.iter (fun fn ->
      Hashtbl.replace pinned_arity fn ();
      Hashtbl.replace fn_arity fn t.st_arity
    ) t.st_entries
  ) tables;
  let frames = Hashtbl.create (List.length assembled * 2) in
  let roots = Hashtbl.create (List.length assembled * 2) in
  List.iter (fun (nm, code) ->
    let fr = infer_frame code in
    let rt = infer_roots code in
    Hashtbl.replace frames nm fr;
    Hashtbl.replace roots nm rt;
    if not (Hashtbl.mem pinned_arity nm) then
      Hashtbl.replace fn_arity nm (infer_stack_arity fr code)
  ) assembled;
  let arity_of nm = match Hashtbl.find_opt fn_arity nm with Some a -> a | None -> 0 in
  (* Fixed point for direct-only function arities (for tail/call forwarding). *)
  let changed = ref true in
  let iters = ref 0 in
  while !changed && !iters < 16 do
    changed := false;
    incr iters;
    List.iter (fun (nm, code) ->
      if not (Hashtbl.mem pinned_arity nm) then
        let m = live_in_arg_mask arity_of tbl_arity code in
        let a = max (arity_of nm) (mask_to_arity m) in
        if a > arity_of nm then (Hashtbl.replace fn_arity nm a; changed := true)
    ) assembled
  done;
  let funcs = List.map (fun (nm, code) ->
    {
      sf_name = nm;
      sf_arity = arity_of nm;
      sf_frame = z_of_int (Hashtbl.find frames nm);
      sf_roots = z_of_int (Hashtbl.find roots nm);
      sf_code = Array.to_list code;
    }
  ) assembled in
  { sp_funcs = funcs; sp_tables = tables; sp_rt = runtime_allowlist }

let diagnose_failure prog =
  List.iter (fun t ->
    if not (check_table prog t) then
      Printf.eprintf "  FAIL table %s (arity=%d, entries=%d)\n%!"
        t.st_name t.st_arity (List.length t.st_entries)
  ) prog.sp_tables;
  let shown = ref 0 in
  List.iter (fun f ->
    if not (check_func prog f) && !shown < 10 then (
      incr shown;
      let inv = infer_func prog f in
      Printf.eprintf "  FAIL func %s (arity=%d, frame=%s, roots=%s, insns=%d)\n%!"
        f.sf_name f.sf_arity
        (Big_int_Z.string_of_big_int f.sf_frame)
        (Big_int_Z.string_of_big_int f.sf_roots)
        (List.length f.sf_code);
      let rec find_bad pc = function
        | [] -> ()
        | ins :: rest ->
            (match ZMap.find (z_of_int pc) inv with
             | None -> find_bad (pc + 1) rest
             | Some a ->
                 match check_ins prog f pc a ins with
                 | None ->
                     Printf.eprintf "    at pc=%d: check_ins returned None (rsp_act=%b rsp_chk=%b roots_chk=%b rp_adj=%s)\n%!"
                       pc a.as_rsp_active a.as_rsp_checked a.as_roots_checked
                       (Big_int_Z.string_of_big_int a.as_rp_adj)
                 | Some succs ->
                     let ok = List.for_all (fun (npc, na) ->
                       npc < List.length f.sf_code &&
                       match ZMap.find (z_of_int npc) inv with
                       | Some ta -> abs_sub na ta
                       | None -> false
                     ) succs in
                     if not ok then
                       Printf.eprintf "    at pc=%d: successor subsumption failed\n%!" pc
                     else
                       find_bad (pc + 1) rest)
      in
      find_bad 0 f.sf_code
    )
  ) prog.sp_funcs

let () =
  if Array.length Sys.argv <> 2 then (
    Printf.eprintf "usage: anf-sfi-verify FILE.s\n";
    exit 2
  );
  let path = Sys.argv.(1) in
  let t0 = Unix.gettimeofday () in
  let raw_funcs, tables, stubs = parse_asm_file path in
  let prog = build_sfi_prog raw_funcs tables in
  let t1 = Unix.gettimeofday () in
  let ok = sfi_valid prog in
  let t2 = Unix.gettimeofday () in
  let n_insns = List.fold_left (fun acc f -> acc + List.length f.sf_code) 0 prog.sp_funcs in
  let n_tbl_entries = List.fold_left (fun acc t -> acc + List.length t.st_entries) 0 prog.sp_tables in
  if ok then (
    Printf.printf "SFI OK: %s (%d funcs, %d insns, %d tables/%d entries, %d C stubs; parse %.3fs, verify %.3fs)\n%!"
      path (List.length prog.sp_funcs) n_insns
      (List.length prog.sp_tables) n_tbl_entries (List.length stubs)
      (t1 -. t0) (t2 -. t1);
    exit 0
  ) else (
    Printf.eprintf "SFI REJECTED: %s (parse %.3fs, verify %.3fs)\n%!"
      path (t1 -. t0) (t2 -. t1);
    diagnose_failure prog;
    exit 1
  )
