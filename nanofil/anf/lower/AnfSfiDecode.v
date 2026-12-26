(** Verifying emitted assembly directly on nanofil's structured
    [Backend.Asm.line] representation avoids printing AT&T text and parsing
    it back in OCaml. This module defines [decode_sfi_lines], which
    translates structured assembly lines into an [AnfSfi.sfi_prog] while
    rejecting or mapping to [AnfSfi.IBad] every unrecognized opcode,
    register, addressing mode, or disallowed section directive.

    It also defines the end-to-end certified emission entry point
    [verify_and_encode_so]. That pipeline decodes the structured lines,
    runs the proved verifier [AnfSfiValid.sfi_valid], assembles the exact
    same lines with [Backend.Encode.encode_lines], and links a loadable ELF
    shared object directly with [Backend.Elf.so_image]. *)

From Stdlib Require Import String ZArith List Ascii Bool.
From Nanofil Require Import Maps.
From Backend Require Import Text Asm Encode Elf.
From Anf Require Import AnfSfi AnfSfiValid.
Import ListNotations.
Local Open Scope Z_scope.

(** ## String and Register Helpers *)

Definition str_prefix (pfx s : string) : bool :=
  let fix go p t :=
    match p, t with
    | EmptyString, _ => true
    | String c1 p', String c2 t' => Ascii.eqb c1 c2 && go p' t'
    | _, EmptyString => false
    end in
  go pfx s.

Definition str_drop (n : nat) (s : string) : string :=
  let fix go k t :=
    match k, t with
    | O, _ => t
    | S k', String _ t' => go k' t'
    | S _, EmptyString => EmptyString
    end in
  go n s.

Definition parse_nat_dec (s : string) : option nat :=
  let fix go (t : string) (acc : nat) (seen : bool) : option nat :=
    match t with
    | EmptyString => if seen then Some acc else None
    | String c t' =>
        let n := nat_of_ascii c in
        if (48 <=? n)%nat && (n <=? 57)%nat then
          go t' (acc * 10 + (n - 48))%nat true
        else None
    end in
  go s 0%nat false.

Definition dec_reg32 (r : string) : option gpr :=
  if String.eqb r "eax"%string then Some RAx
  else if String.eqb r "ebx"%string then Some RBx
  else if String.eqb r "ecx"%string then Some RCx
  else if String.eqb r "edx"%string then Some RDx
  else if String.eqb r "esi"%string then Some RSi
  else if String.eqb r "edi"%string then Some RDi
  else if String.eqb r "ebp"%string then Some RBp
  else if String.eqb r "esp"%string then Some RSp
  else if String.eqb r "r8d"%string then Some R8
  else if String.eqb r "r9d"%string then Some R9
  else if String.eqb r "r10d"%string then Some R10
  else if String.eqb r "r11d"%string then Some R11
  else if String.eqb r "r12d"%string then Some R12
  else if String.eqb r "r13d"%string then Some R13
  else if String.eqb r "r14d"%string then Some R14
  else if String.eqb r "r15d"%string then Some R15
  else None.

Definition dec_reg64 (r : string) : option gpr :=
  if String.eqb r "rax"%string then Some RAx
  else if String.eqb r "rbx"%string then Some RBx
  else if String.eqb r "rcx"%string then Some RCx
  else if String.eqb r "rdx"%string then Some RDx
  else if String.eqb r "rsi"%string then Some RSi
  else if String.eqb r "rdi"%string then Some RDi
  else if String.eqb r "rbp"%string then Some RBp
  else if String.eqb r "rsp"%string then Some RSp
  else if String.eqb r "r8"%string then Some R8
  else if String.eqb r "r9"%string then Some R9
  else if String.eqb r "r10"%string then Some R10
  else if String.eqb r "r11"%string then Some R11
  else if String.eqb r "r12"%string then Some R12
  else if String.eqb r "r13"%string then Some R13
  else if String.eqb r "r14"%string then Some R14
  else if String.eqb r "r15"%string then Some R15
  else None.

Definition dec_cond (s : string) : option cond :=
  if String.eqb s "e"%string || String.eqb s "z"%string then Some CE
  else if String.eqb s "ne"%string || String.eqb s "nz"%string then Some CNE
  else if String.eqb s "l"%string then Some CL
  else if String.eqb s "le"%string then Some CLE
  else if String.eqb s "g"%string then Some CG
  else if String.eqb s "ge"%string then Some CGE
  else if String.eqb s "b"%string then Some CB
  else if String.eqb s "be"%string then Some CBE
  else if String.eqb s "a"%string then Some CA
  else if String.eqb s "ae"%string then Some CAE
  else None.

Definition dec_alu32 (op : string) : option alu32 :=
  if String.eqb op "add"%string then Some AluAdd
  else if String.eqb op "sub"%string then Some AluSub
  else if String.eqb op "imul"%string then Some AluMul
  else if String.eqb op "and"%string then Some AluAnd
  else if String.eqb op "or"%string then Some AluOr
  else if String.eqb op "xor"%string then Some AluXor
  else if String.eqb op "shl"%string then Some AluShl
  else if String.eqb op "shr"%string then Some AluShr
  else None.

(** ## Structured Operand and Instruction Decoding *)

Definition dec_imm (o : operand) : option Z :=
  match o with
  | OImm (ELit (LInt k)) => Some k
  | _ => None
  end.

Definition dec_ir (o : operand) : option imm_or_reg :=
  match o with
  | OImm (ELit (LInt k)) => Some (IRImm k)
  | OReg r => option_map IRReg (dec_reg32 r)
  | _ => None
  end.

Definition dec_op32 (o : operand) : option op32 :=
  match o with
  | OImm (ELit (LInt k)) => Some (O32Imm k)
  | OReg r => option_map O32Reg (dec_reg32 r)
  | OMem (LInt off) b =>
      if String.eqb b "rsp"%string then Some (O32Stack off)
      else if String.eqb b "r15"%string then Some (O32Root off)
      else None
  | OMemScale (LInt disp) b i s =>
      if String.eqb b "r14"%string && (s =? 2) then
        option_map (O32Arena disp) (dec_reg64 i)
      else None
  | _ => None
  end.

(** Rocq expands string patterns into tests on individual bits. Passing the
    fallback as a function keeps extraction from copying the ALU and branch
    decoders into every failed test. *)
Definition dec_ins (lbls : smap nat) (l : line) : sfi_ins :=
  match l with
  | Ins op suf os =>
      let fallback (_ : unit) :=
        match suf, os with
        | Some "l"%string, [src; OReg rd] =>
            match dec_alu32 op, dec_op32 src, dec_reg32 rd with
            | Some alu, Some s, Some d => IAlu32 alu s d
            | _, _, _ => IBad
            end
        | _, _ =>
            let full := match suf with Some s => (op ++ s)%string | None => op end in
            if str_prefix "set"%string full then
              match os with
              | [OReg "al"%string] =>
                  match dec_cond (str_drop 3 full) with
                  | Some cc => ISetccAl cc
                  | None => IBad
                  end
              | _ => IBad
              end
            else if str_prefix "j"%string full then
              match os with
              | [OSym (ELit (LSym tgt))] =>
                  match dec_cond (str_drop 1 full) with
                  | None => IBad
                  | Some cc =>
                      if String.eqb tgt "anf_trap"%string then IJcc cc TTrap
                      else match sm_find tgt lbls with
                           | Some pc => IJcc cc (TLocal pc)
                           | None => IBad
                           end
                  end
              | _ => IBad
              end
            else IBad
        end in
      match op, suf, os with
      | "ret"%string, None, [] | "retq"%string, None, [] => IRet
      | "ud2"%string, None, [] => IUd2
      | "mov"%string, Some "l"%string, [src; dst] =>
          match dst with
          | OReg rd =>
              match dec_reg32 rd, dec_op32 src with
              | Some r, Some s => IMov32 s r
              | _, _ => IBad
              end
          | OMem (LInt off) b =>
              match dec_ir src with
              | Some s =>
                  if String.eqb b "rsp"%string then IStoreStack32 s off
                  else if String.eqb b "r15"%string then IStoreRoot32 s off
                  else IBad
              | None => IBad
              end
          | OMemScale (LInt disp) b i sc =>
              if String.eqb b "r14"%string && (sc =? 2) then
                match dec_ir src, dec_reg64 i with
                | Some s, Some idx => IStoreArena32 s disp idx
                | _, _ => IBad
                end
              else IBad
          | _ => IBad
          end
      | "lea"%string, Some "l"%string, [OMemIndex (LInt 0) "r12"%string "r12"%string; OReg rd] =>
          match dec_reg32 rd with Some r => ILea32DoubleR12 r | None => IBad end
      | "imul"%string, Some "l"%string, [OImm (ELit (LInt k)); OReg rs; OReg rd] =>
          match dec_reg32 rs, dec_reg32 rd with
          | Some s, Some d => IImul32Imm k s d
          | _, _ => IBad
          end
      | "neg"%string, Some "l"%string, [OReg rd] =>
          match dec_reg32 rd with Some d => INeg32 d | None => IBad end
      | "movzbl"%string, None, [OReg "al"%string; OReg rd] =>
          match dec_reg32 rd with Some d => IMovzblAl d | None => IBad end
      | "cmp"%string, Some "l"%string, [rhs; lhs] =>
          match dec_op32 rhs, dec_op32 lhs with
          | Some r, Some l => ICmp32 r l
          | _, _ => IBad
          end
      | "test"%string, Some "l"%string, [rhs; lhs] =>
          match dec_ir rhs, dec_ir lhs with
          | Some r, Some l => ITest32 r l
          | _, _ => IBad
          end
      | "sub"%string, Some "q"%string, [OImm (ELit (LInt n)); OReg "rsp"%string] => ISubRsp n
      | "add"%string, Some "q"%string, [OImm (ELit (LInt n)); OReg "rsp"%string] => IAddRsp n
      | "cmp"%string, Some "q"%string, [ORip (ELit (LSym "anf_stack_limit"%string)); OReg "rsp"%string] =>
          ICmpStackLimit
      | "cmp"%string, Some "q"%string, [ORip (ELit (LSym "anf_roots_limit"%string)); OReg "rax"%string] =>
          ICmpRootsLimit
      | "add"%string, Some "q"%string, [OImm (ELit (LInt n)); OReg "r15"%string] => IAddR15 n
      | "sub"%string, Some "q"%string, [OImm (ELit (LInt n)); OReg "r15"%string] => ISubR15 n
      | "mov"%string, Some "q"%string, [OReg "r14"%string; OReg "rdi"%string] => IMovR14Rdi
      | "mov"%string, Some "q"%string, [OReg "r15"%string; OReg "rsi"%string] => IMovR15Rsi
      | "mov"%string, Some "q"%string, [OMemScale (LInt 0) "rbp"%string "rax"%string 4; OReg "rbp"%string] =>
          ILoadTableInd
      | "lea"%string, Some "q"%string, [OMem (LInt off) "r15"%string; OReg "rax"%string] =>
          ILeaRoot off RAx
      | "lea"%string, Some "q"%string, [OMem (LInt off) "r15"%string; OReg "rsi"%string] =>
          ILeaRoot off RSi
      | "lea"%string, Some "q"%string, [ORip (ELit (LSym tbl)); OReg "rbp"%string] =>
          ILeaTable tbl
      | "jmp"%string, None, [OInd (OReg "rbp"%string)] => ITailInd
      | "jmp"%string, None, [OSym (ELit (LSym tgt))] =>
          if String.eqb tgt "anf_trap"%string then IJmp TTrap
          else match sm_find tgt lbls with
               | Some pc => IJmp (TLocal pc)
               | None => if str_prefix "."%string tgt then IBad else ITailDirect tgt
               end
      | "call"%string, None, [OInd (OReg "rbp"%string)] => ICallInd
      | "call"%string, None, [OPlt (LSym sym)] => ICallRt sym
      | "call"%string, None, [OSym (ELit (LSym tgt))] =>
          if str_prefix "."%string tgt then IBad else ICallDirect tgt
      | _, _, _ => fallback tt
      end
  | _ => IBad
  end.

(** ## Allowlisted Runtime Helpers and C Entry Stubs *)

Definition is_c_entry_stub (nm : string) : bool :=
  String.eqb nm "anf_main"%string
  || (str_prefix "anf_apply"%string nm
      && match parse_nat_dec (str_drop 9 nm) with
         | Some n => (1 <=? n)%nat && (n <=? 16)%nat
         | None => false
         end).

Definition sfi_runtime_allowlist : list rt_entry :=
  map (fun s => mkrte s true)
    ["anf_lower_reserve"; "anf_p_str_cons"; "anf_p_str_tail"; "anf_p_substring";
     "anf_p_str_append"; "anf_p_str_concat"; "anf_p_str_of_list"; "anf_p_str_of_rev";
     "anf_p_list_of_str"]%string
  ++ map (fun s => mkrte s false)
    ["anf_p_abs"; "anf_p_add"; "anf_p_cmp"; "anf_p_div"; "anf_p_even"; "anf_p_half";
     "anf_p_land"; "anf_p_list_length"; "anf_p_lor"; "anf_p_lowbyte"; "anf_p_lxor";
     "anf_p_max"; "anf_p_max0"; "anf_p_min"; "anf_p_mod"; "anf_p_mul"; "anf_p_neg";
     "anf_p_odd"; "anf_p_pow"; "anf_p_pred"; "anf_p_pred0"; "anf_p_pred1"; "anf_p_quot";
     "anf_p_rem"; "anf_p_shiftl"; "anf_p_shiftr"; "anf_p_str_compare"; "anf_p_str_eqb";
     "anf_p_str_hash"; "anf_p_str_head"; "anf_p_str_length"; "anf_p_sub"; "anf_p_sub0";
     "anf_p_sub1"; "anf_p_succ"; "anf_p_testbit"; "anf_p_xI"; "anf_p_xO"; "anf_p_zpos"]%string.

(** ## Section Splitter, Stub Verifier, and Untrusted Header Inference *)

Definition lit_eqb (a b : lit) : bool :=
  match a, b with
  | LInt x, LInt y => x =? y
  | LSym x, LSym y => String.eqb x y
  | _, _ => false
  end.

Fixpoint expr_eqb (a b : expr) : bool :=
  match a, b with
  | ELit x, ELit y => lit_eqb x y
  | EAdd x1 x2, EAdd y1 y2 => expr_eqb x1 y1 && expr_eqb x2 y2
  | _, _ => false
  end.

Fixpoint operand_eqb (a b : operand) : bool :=
  match a, b with
  | OImm x, OImm y => expr_eqb x y
  | OReg x, OReg y => String.eqb x y
  | OMem d1 b1, OMem d2 b2 => lit_eqb d1 d2 && String.eqb b1 b2
  | OMemIndex d1 b1 i1, OMemIndex d2 b2 i2 =>
      lit_eqb d1 d2 && String.eqb b1 b2 && String.eqb i1 i2
  | OMemScale d1 b1 i1 s1, OMemScale d2 b2 i2 s2 =>
      lit_eqb d1 d2 && String.eqb b1 b2 && String.eqb i1 i2 && (s1 =? s2)
  | ORip x, ORip y => expr_eqb x y
  | OGotpcrel x, OGotpcrel y => lit_eqb x y
  | OPlt x, OPlt y => lit_eqb x y
  | OGottpoff x, OGottpoff y => lit_eqb x y
  | OFs x, OFs y => operand_eqb x y
  | OSym x, OSym y => expr_eqb x y
  | OInd x, OInd y => operand_eqb x y
  | _, _ => false
  end.

Definition opt_str_eqb (a b : option string) : bool :=
  match a, b with
  | None, None => true
  | Some x, Some y => String.eqb x y
  | _, _ => false
  end.

Definition list_eqb {A : Type} (eqb : A -> A -> bool) : list A -> list A -> bool :=
  fix go xs ys :=
    match xs, ys with
    | [], [] => true
    | x :: xr, y :: yr => eqb x y && go xr yr
    | _, _ => false
    end.

Definition ins_line_eqb (a b : line) : bool :=
  match a, b with
  | Ins op1 s1 os1, Ins op2 s2 os2 =>
      String.eqb op1 op2 && opt_str_eqb s1 s2 && list_eqb operand_eqb os1 os2
  | _, _ => false
  end.

Definition dec_ains (op suf : string) (os : list operand) : line :=
  Ins op (Some suf) os.

Definition dec_ainsn (op : string) (os : list operand) : line :=
  Ins op None os.

Definition expected_c_main_body (poolw : Z) : list line :=
  let pool_call :=
    if 0 <? poolw then
      [dec_ains "mov"%string "q"%string [OReg "r14"%string; OReg "rdi"%string];
       dec_ains "mov"%string "q"%string [OMem (LInt 0) "rsp"%string; OReg "rsi"%string];
       dec_ains "lea"%string "q"%string [ORip (ELit (LSym "anf_pool"%string)); OReg "rdx"%string];
       dec_ainsn "call"%string [OPlt (LSym "anf_lower_pool"%string)]]
    else [] in
  [dec_ains "push"%string "q"%string [OReg "rbx"%string];
   dec_ains "push"%string "q"%string [OReg "rbp"%string];
   dec_ains "push"%string "q"%string [OReg "r12"%string];
   dec_ains "push"%string "q"%string [OReg "r13"%string];
   dec_ains "push"%string "q"%string [OReg "r14"%string];
   dec_ains "push"%string "q"%string [OReg "r15"%string];
   dec_ains "sub"%string "q"%string [OImm (ELit (LInt 8)); OReg "rsp"%string];
   dec_ains "mov"%string "q"%string [OReg "rdi"%string; OReg "r14"%string];
   dec_ains "mov"%string "q"%string [OReg "rsi"%string; OMem (LInt 0) "rsp"%string];
   dec_ains "lea"%string "q"%string [ORip (ELit (LSym "anf_stack_limit"%string)); OReg "rdx"%string];
   dec_ains "lea"%string "q"%string [ORip (ELit (LSym "anf_roots_limit"%string)); OReg "rcx"%string];
   dec_ainsn "call"%string [OPlt (LSym "anf_native_enter"%string)]]
  ++ pool_call
  ++ [dec_ains "mov"%string "q"%string [OMem (LInt 0) "rsp"%string; OReg "rax"%string];
      dec_ains "mov"%string "l"%string [OMem (LInt 0) "rax"%string; OReg "r12d"%string];
      dec_ains "mov"%string "l"%string [OMem (LInt 12) "rax"%string; OReg "r13d"%string];
      dec_ains "mov"%string "l"%string [OMem (LInt 20) "rax"%string; OReg "ecx"%string];
      dec_ains "lea"%string "q"%string [OMemScale (LInt 64) "rax"%string "rcx"%string 4; OReg "r15"%string];
      dec_ainsn "call"%string [OSym (ELit (LSym "anf_run"%string))];
      dec_ains "mov"%string "q"%string [OMem (LInt 0) "rsp"%string; OReg "rcx"%string];
      dec_ains "mov"%string "l"%string [OReg "r12d"%string; OMem (LInt 0) "rcx"%string];
      dec_ains "add"%string "q"%string [OImm (ELit (LInt 8)); OReg "rsp"%string];
      dec_ains "pop"%string "q"%string [OReg "r15"%string];
      dec_ains "pop"%string "q"%string [OReg "r14"%string];
      dec_ains "pop"%string "q"%string [OReg "r13"%string];
      dec_ains "pop"%string "q"%string [OReg "r12"%string];
      dec_ains "pop"%string "q"%string [OReg "rbp"%string];
      dec_ains "pop"%string "q"%string [OReg "rbx"%string];
      dec_ainsn "ret"%string []].

Definition dec_arg_reg32 (i : nat) : option string :=
  match i with
  | 0%nat => Some "edi"%string
  | 1%nat => Some "esi"%string
  | 2%nat => Some "edx"%string
  | 3%nat => Some "ecx"%string
  | 4%nat => Some "r8d"%string
  | 5%nat => Some "r9d"%string
  | _ => None
  end.

Definition check_c_apply_body (n : nat) (count : Z) (actual : list line) : bool :=
  let out_bytes := 8 * Z.of_nat (n - 6) in
  let st_off := out_bytes in
  let fid_off := out_bytes + 8 in
  let arg_off (i : nat) := out_bytes + 16 + 4 * Z.of_nat i in
  let needed := out_bytes + 16 + 4 * Z.of_nat n in
  let frame := 8 + 16 * ((needed + 7) / 16) in
  let save_in :=
    let fix go (i : nat) : list line :=
      match i with
      | O => []
      | S i' =>
          let p :=
            match i' with
            | 0%nat => [dec_ains "mov"%string "l"%string [OReg "ecx"%string; OMem (LInt (arg_off 0%nat)) "rsp"%string]]
            | 1%nat => [dec_ains "mov"%string "l"%string [OReg "r8d"%string; OMem (LInt (arg_off 1%nat)) "rsp"%string]]
            | 2%nat => [dec_ains "mov"%string "l"%string [OReg "r9d"%string; OMem (LInt (arg_off 2%nat)) "rsp"%string]]
            | _ =>
                let c_off := frame + 56 + 8 * Z.of_nat (i' - 3) in
                [dec_ains "mov"%string "l"%string [OMem (LInt c_off) "rsp"%string; OReg "eax"%string];
                 dec_ains "mov"%string "l"%string [OReg "eax"%string; OMem (LInt (arg_off i')) "rsp"%string]]
            end in
          go i' ++ p
      end in
    go n in
  let load_out :=
    let fix go (i : nat) : list line :=
      match i with
      | O => []
      | S i' =>
          let p :=
            match dec_arg_reg32 i' with
            | Some r => [dec_ains "mov"%string "l"%string [OMem (LInt (arg_off i')) "rsp"%string; OReg r]]
            | None =>
                let o_off := 8 * Z.of_nat (i' - 6) in
                [dec_ains "mov"%string "l"%string [OMem (LInt (arg_off i')) "rsp"%string; OReg "eax"%string];
                 dec_ains "mov"%string "l"%string [OReg "eax"%string; OMem (LInt o_off) "rsp"%string]]
            end in
          go i' ++ p
      end in
    go n in
  let pre :=
    [dec_ains "push"%string "q"%string [OReg "rbx"%string];
     dec_ains "push"%string "q"%string [OReg "rbp"%string];
     dec_ains "push"%string "q"%string [OReg "r12"%string];
     dec_ains "push"%string "q"%string [OReg "r13"%string];
     dec_ains "push"%string "q"%string [OReg "r14"%string];
     dec_ains "push"%string "q"%string [OReg "r15"%string];
     dec_ains "sub"%string "q"%string [OImm (ELit (LInt frame)); OReg "rsp"%string];
     dec_ains "mov"%string "q"%string [OReg "rdi"%string; OReg "r14"%string];
     dec_ains "mov"%string "q"%string [OReg "rsi"%string; OMem (LInt st_off) "rsp"%string];
     dec_ains "mov"%string "l"%string [OReg "edx"%string; OMem (LInt fid_off) "rsp"%string]]
    ++ save_in
    ++ [dec_ains "lea"%string "q"%string [ORip (ELit (LSym "anf_stack_limit"%string)); OReg "rdx"%string];
        dec_ains "lea"%string "q"%string [ORip (ELit (LSym "anf_roots_limit"%string)); OReg "rcx"%string];
        dec_ainsn "call"%string [OPlt (LSym "anf_native_enter"%string)];
        dec_ains "mov"%string "q"%string [OMem (LInt st_off) "rsp"%string; OReg "rax"%string];
        dec_ains "mov"%string "l"%string [OMem (LInt 0) "rax"%string; OReg "r12d"%string];
        dec_ains "mov"%string "l"%string [OMem (LInt 12) "rax"%string; OReg "r13d"%string];
        dec_ains "mov"%string "l"%string [OMem (LInt 20) "rax"%string; OReg "ecx"%string];
        dec_ains "lea"%string "q"%string [OMemScale (LInt 64) "rax"%string "rcx"%string 4; OReg "r15"%string]] in
  let post :=
    load_out
    ++ [dec_ainsn "call"%string [OInd (OReg "rbp"%string)];
        dec_ains "mov"%string "q"%string [OMem (LInt st_off) "rsp"%string; OReg "rcx"%string];
        dec_ains "mov"%string "l"%string [OReg "r12d"%string; OMem (LInt 0) "rcx"%string];
        dec_ains "add"%string "q"%string [OImm (ELit (LInt frame)); OReg "rsp"%string];
        dec_ains "pop"%string "q"%string [OReg "r15"%string];
        dec_ains "pop"%string "q"%string [OReg "r14"%string];
        dec_ains "pop"%string "q"%string [OReg "r13"%string];
        dec_ains "pop"%string "q"%string [OReg "r12"%string];
        dec_ains "pop"%string "q"%string [OReg "rbp"%string];
        dec_ains "pop"%string "q"%string [OReg "rbx"%string];
        dec_ainsn "ret"%string []] in
  if count <=? 0 then
    list_eqb ins_line_eqb actual (pre ++ [dec_ainsn "jmp"%string [OSym (ELit (LSym "anf_trap"%string))]] ++ post)
  else
    let pre2 := pre ++ [dec_ains "mov"%string "l"%string [OMem (LInt fid_off) "rsp"%string; OReg "eax"%string]] in
    let post2 :=
      [dec_ains "test"%string "l"%string [OImm (ELit (LInt 1)); OReg "eax"%string];
       dec_ainsn "jnz"%string [OSym (ELit (LSym "anf_trap"%string))];
       dec_ains "cmp"%string "l"%string [OImm (ELit (LInt (2 * count))); OReg "eax"%string];
       dec_ainsn "jae"%string [OSym (ELit (LSym "anf_trap"%string))];
       dec_ains "lea"%string "q"%string [ORip (ELit (LSym ("anf_fns" ++ decimal (Z.of_nat n))%string)); OReg "rbp"%string];
       dec_ains "mov"%string "q"%string [OMemScale (LInt 0) "rbp"%string "rax"%string 4; OReg "rbp"%string]]
      ++ post in
    let k_idx := length pre2 in
    match nth_error actual k_idx with
    | Some (Ins "sub"%string (Some "l"%string) [OImm (ELit (LInt _)); OReg "eax"%string]) =>
        list_eqb ins_line_eqb (firstn k_idx actual) pre2
        && list_eqb ins_line_eqb (skipn (S k_idx) actual) post2
    | _ => false
    end.

Inductive dsec := DSecNone | DSecText | DSecRelro | DSecRodata | DSecBss | DSecNote.

Inductive drodata :=
| DRoNone
| DRoStart
| DRoLabeled
| DRoWords (decl count : Z).

Record dec_acc := mkda {
  da_sec : dsec;
  da_cur_fn : option (string * list line);   (* reversed body lines *)
  da_funcs : list (string * list line);      (* reversed list *)
  da_stubs : list (string * list line);      (* reversed list of anf_main / anf_applyN *)
  da_trap : option (list line);
  da_cur_tbl : option (string * nat * list string);
  da_tables : list sfi_table;
  da_rodata : drodata;
  da_bss : list line                         (* reversed .bss lines *)
}.

Definition flush_da_fn (st : dec_acc) : dec_acc :=
  match da_cur_fn st with
  | None => st
  | Some (nm, ls_r) =>
      let ls := rev ls_r in
      if String.eqb nm "anf_trap"%string then
        mkda (da_sec st) None (da_funcs st) (da_stubs st) (Some ls)
             (da_cur_tbl st) (da_tables st) (da_rodata st) (da_bss st)
      else if is_c_entry_stub nm then
        mkda (da_sec st) None (da_funcs st) ((nm, ls) :: da_stubs st) (da_trap st)
             (da_cur_tbl st) (da_tables st) (da_rodata st) (da_bss st)
      else
        mkda (da_sec st) None ((nm, ls) :: da_funcs st) (da_stubs st) (da_trap st)
             (da_cur_tbl st) (da_tables st) (da_rodata st) (da_bss st)
  end.

Definition flush_da_tbl (st : dec_acc) : dec_acc :=
  match da_cur_tbl st with
  | None => st
  | Some (nm, ar, es_r) =>
      let t := mkstbl nm ar (rev es_r) in
      mkda (da_sec st) (da_cur_fn st) (da_funcs st) (da_stubs st) (da_trap st)
           None (t :: da_tables st) (da_rodata st) (da_bss st)
  end.

Definition step_line (st : dec_acc) (l : line) : option dec_acc :=
  match l with
  | Dir (DSection SText) =>
      let st := flush_da_tbl st in
      Some (mkda DSecText (da_cur_fn st) (da_funcs st) (da_stubs st) (da_trap st)
                 None (da_tables st) (da_rodata st) (da_bss st))
  | Dir (DSection SDataRelRo) =>
      let st := flush_da_tbl (flush_da_fn st) in
      Some (mkda DSecRelro None (da_funcs st) (da_stubs st) (da_trap st)
                 None (da_tables st) (da_rodata st) (da_bss st))
  | Dir (DSection SRodata) =>
      let st := flush_da_tbl (flush_da_fn st) in
      match da_rodata st with
      | DRoNone =>
          Some (mkda DSecRodata None (da_funcs st) (da_stubs st) (da_trap st)
                     None (da_tables st) DRoStart (da_bss st))
      | _ => None
      end
  | Dir (DSection SBss) =>
      let st := flush_da_tbl (flush_da_fn st) in
      Some (mkda DSecBss None (da_funcs st) (da_stubs st) (da_trap st)
                 None (da_tables st) (da_rodata st) (da_bss st))
  | Dir (DSection SNoteGnuStack) =>
      let st := flush_da_tbl (flush_da_fn st) in
      Some (mkda DSecNote None (da_funcs st) (da_stubs st) (da_trap st)
                 None (da_tables st) (da_rodata st) (da_bss st))
  | Dir (DSection _) => None
  | _ =>
      match da_sec st with
      | DSecText =>
          match l with
          | Dir (DP2align _) => Some st
          | Dir (DGlobl (LSym sym)) => if is_c_entry_stub sym then Some st else None
          | Dir (DType _ _) => Some st
          | Dir (DSize _) => Some (flush_da_fn st)
          | Label (LSym lbl) =>
              if str_prefix "."%string lbl then
                match da_cur_fn st with
                | None => None
                | Some (nm, ls_r) =>
                    Some (mkda DSecText (Some (nm, l :: ls_r)) (da_funcs st) (da_stubs st)
                               (da_trap st) (da_cur_tbl st) (da_tables st) (da_rodata st) (da_bss st))
                end
              else
                let st := flush_da_fn st in
                Some (mkda DSecText (Some (lbl, [])) (da_funcs st) (da_stubs st)
                           (da_trap st) (da_cur_tbl st) (da_tables st) (da_rodata st) (da_bss st))
          | Ins _ _ _ =>
              match da_cur_fn st with
              | None => None
              | Some (nm, ls_r) =>
                  Some (mkda DSecText (Some (nm, l :: ls_r)) (da_funcs st) (da_stubs st)
                             (da_trap st) (da_cur_tbl st) (da_tables st) (da_rodata st) (da_bss st))
              end
          | _ => None
          end
      | DSecRelro =>
          match l with
          | Dir (DP2align _) => Some st
          | Label (LSym lbl) =>
              if str_prefix "anf_fns"%string lbl then
                match parse_nat_dec (str_drop 7 lbl) with
                | Some ar =>
                    let st := flush_da_tbl st in
                    Some (mkda DSecRelro None (da_funcs st) (da_stubs st) (da_trap st)
                               (Some (lbl, ar, [])) (da_tables st) (da_rodata st) (da_bss st))
                | None => None
                end
              else None
          | Dir (DQuad (ELit (LSym sym))) =>
              match da_cur_tbl st with
              | Some (nm, ar, es_r) =>
                  Some (mkda DSecRelro None (da_funcs st) (da_stubs st) (da_trap st)
                             (Some (nm, ar, sym :: es_r)) (da_tables st) (da_rodata st) (da_bss st))
              | None => None
              end
          | _ => None
          end
      | DSecRodata =>
          match da_rodata st, l with
          | DRoStart, Dir (DP2align (LInt 2)) => Some st
          | DRoStart, Label (LSym "anf_pool"%string) =>
              Some (mkda DSecRodata None (da_funcs st) (da_stubs st) (da_trap st)
                         None (da_tables st) DRoLabeled (da_bss st))
          | DRoLabeled, Dir (DLong (LInt n)) =>
              if 0 <? n then
                Some (mkda DSecRodata None (da_funcs st) (da_stubs st) (da_trap st)
                           None (da_tables st) (DRoWords n 0) (da_bss st))
              else None
          | DRoWords decl cnt, Dir (DLong (LInt _)) =>
              Some (mkda DSecRodata None (da_funcs st) (da_stubs st) (da_trap st)
                         None (da_tables st) (DRoWords decl (cnt + 1)) (da_bss st))
          | _, _ => None
          end
      | DSecNote => None
      | DSecBss =>
          match l with
          | Dir (DP2align (LInt 3))
          | Label (LSym "anf_stack_limit"%string)
          | Label (LSym "anf_roots_limit"%string)
          | Dir (DZero (LInt 8)) =>
              Some (mkda DSecBss None (da_funcs st) (da_stubs st) (da_trap st)
                         None (da_tables st) (da_rodata st) (l :: da_bss st))
          | _ => None
          end
      | DSecNone => None
      end
  end.

Definition assemble_func_lines (ls : list line) : list sfi_ins :=
  let '(_, lbls) :=
    fold_left (fun acc l =>
                 let '(pc, m) := acc in
                 match l with
                 | Label (LSym s) => (pc, sm_add s pc m)
                 | _ => (S pc, m)
                 end) ls (0%nat, sm_empty) in
  rev (fold_left (fun acc l =>
                    match l with
                    | Label _ => acc
                    | _ => dec_ins lbls l :: acc
                    end) ls []).

Definition infer_frame_code (code : list sfi_ins) : Z :=
  match find (fun i => match i with ISubRsp _ => true | _ => false end) code with
  | Some (ISubRsp n) => n
  | _ => 0
  end.

Definition infer_roots_code (code : list sfi_ins) : Z :=
  let fix go (prev : option sfi_ins) (l : list sfi_ins) (mx : Z) : Z :=
    match l with
    | [] => mx
    | i :: r =>
        let mx' :=
          match prev, i with
          | Some (ILeaRoot off RAx), ICmpRootsLimit => Z.max mx (off / 4)
          | _, ILeaRoot off RSi => Z.max mx (off / 4)
          | _, IStoreRoot32 _ off => Z.max mx ((off + 4) / 4)
          | _, IMov32 (O32Root off) _ => Z.max mx ((off + 4) / 4)
          | _, IAlu32 _ (O32Root off) _ => Z.max mx ((off + 4) / 4)
          | _, IAddR15 k => Z.max mx (k / 4)
          | _, _ => mx
          end in
        go (Some i) r mx'
    end in
  go None code 0.

Definition infer_stack_arity_code (frame : Z) (code : list sfi_ins) : nat :=
  let check_off off a :=
    if frame + 8 <=? off then Nat.max a (6 + Z.to_nat ((off - (frame + 8)) / 8) + 1)%nat
    else a in
  fold_left (fun a i =>
               match i with
               | IMov32 (O32Stack off) _ | IAlu32 _ (O32Stack off) _ => check_off off a
               | ICmp32 (O32Stack off) _ => check_off off a
               | ICmp32 _ (O32Stack off) => check_off off a
               | _ => a
               end) code 0%nat.

Definition arg_reg_bit (r : gpr) : Z :=
  match r with
  | RDi => 1 | RSi => 2 | RDx => 4 | RCx => 8 | R8 => 16 | R9 => 32
  | _ => 0
  end.

Definition arity_mask (ar : nat) : Z :=
  match ar with
  | 0%nat => 0 | 1%nat => 1 | 2%nat => 3 | 3%nat => 7
  | 4%nat => 15 | 5%nat => 31 | _ => 63
  end.

Definition op32_use_mask (o : op32) : Z :=
  match o with
  | O32Reg r => arg_reg_bit r
  | O32Arena _ idx => arg_reg_bit idx
  | _ => 0
  end.

Definition ir_use_mask (o : imm_or_reg) : Z :=
  match o with
  | IRReg r => arg_reg_bit r
  | IRImm _ => 0
  end.

Definition mask_to_arity (m : Z) : nat :=
  if negb (Z.land m 32 =? 0) then 6%nat
  else if negb (Z.land m 16 =? 0) then 5%nat
  else if negb (Z.land m 8 =? 0) then 4%nat
  else if negb (Z.land m 4 =? 0) then 3%nat
  else if negb (Z.land m 2 =? 0) then 2%nat
  else if negb (Z.land m 1 =? 0) then 1%nat
  else 0%nat.

Definition live_in_arg_mask (ar_m tbl_m : smap nat) (code : list sfi_ins) : Z :=
  let n := length code in
  let last_tbl_ar :=
    fold_left (fun acc i =>
                 match i with
                 | ILeaTable tbl => match sm_find tbl tbl_m with Some a => a | None => acc end
                 | _ => acc
                 end) code 0%nat in
  let ins_ud i : Z * Z :=
    match i with
    | IMov32 src dst => (op32_use_mask src, arg_reg_bit dst)
    | ILea32DoubleR12 dst => (0, arg_reg_bit dst)
    | IAlu32 _ src dst => (Z.lor (op32_use_mask src) (arg_reg_bit dst), arg_reg_bit dst)
    | IImul32Imm _ src dst => (arg_reg_bit src, arg_reg_bit dst)
    | INeg32 dst => (arg_reg_bit dst, arg_reg_bit dst)
    | ISetccAl _ => (0, 0)
    | IMovzblAl dst => (0, arg_reg_bit dst)
    | IStoreStack32 src _ | IStoreRoot32 src _ => (ir_use_mask src, 0)
    | IStoreArena32 src _ idx => (Z.lor (ir_use_mask src) (arg_reg_bit idx), 0)
    | ICmp32 rhs lhs => (Z.lor (op32_use_mask rhs) (op32_use_mask lhs), 0)
    | ITest32 rhs lhs => (Z.lor (ir_use_mask rhs) (ir_use_mask lhs), 0)
    | IMovR14Rdi => (0, arg_reg_bit RDi)
    | IMovR15Rsi => (0, arg_reg_bit RSi)
    | ILeaRoot _ dst => (0, arg_reg_bit dst)
    | ICallDirect fn | ITailDirect fn =>
        let a := match sm_find fn ar_m with Some k => k | None => 0%nat end in
        (arity_mask a, 63)
    | ICallInd | ITailInd => (arity_mask last_tbl_ar, 63)
    | ICallRt _ => (3, 63)
    | _ => (0, 0)
    end in
  let numbered_rev :=
    snd (fold_left (fun acc ins =>
                      let '(pc, l) := acc in
                      (S pc, (pc, ins) :: l)) code (0%nat, [])) in
  let succs_of pc ins : list nat :=
    match ins with
    | IJmp (TLocal t) => [t]
    | IJmp TTrap | ITailDirect _ | ITailInd | IRet | IUd2 | IBad => []
    | IJcc _ (TLocal t) => if (S pc <? n)%nat then [t; S pc] else [t]
    | _ => if (S pc <? n)%nat then [S pc] else []
    end in
  let get_live (m : ZMap.t Z) (pc : nat) : Z :=
    match ZMap.find (Z.of_nat pc) m with Some v => v | None => 0 end in
  let pass (live : ZMap.t Z) : ZMap.t Z * bool :=
    fold_left
      (fun acc p =>
         let '(m, ch) := acc in
         let '(pc, ins) := p in
         let out_m := fold_left (fun a s => Z.lor a (get_live m s)) (succs_of pc ins) 0 in
         let '(u, d) := ins_ud ins in
         let in_m := Z.lor u (Z.land out_m (Z.lxor d 63)) in
         if in_m =? get_live m pc then (m, ch)
         else (ZMap.add (Z.of_nat pc) in_m m, true))
      numbered_rev (live, false) in
  let fix loop (fuel : nat) (live : ZMap.t Z) : ZMap.t Z :=
    match fuel with
    | O => live
    | S fuel' =>
        let '(live', ch) := pass live in
        if ch then loop fuel' live' else live'
    end in
  get_live (loop 16%nat (ZMap.empty Z)) 0%nat.

Definition bss_ok (ls : list line) : bool :=
  match ls with
  | [Dir (DP2align (LInt 3));
     Label (LSym "anf_stack_limit"%string);
     Dir (DZero (LInt 8));
     Label (LSym "anf_roots_limit"%string);
     Dir (DZero (LInt 8))] => true
  | _ => false
  end.

Definition rodata_pool_words (ro : drodata) : option Z :=
  match ro with
  | DRoNone => Some 0
  | DRoWords decl cnt => if (0 <? decl) && (decl =? cnt) then Some decl else None
  | _ => None
  end.

Definition stubs_ok (poolw : Z) (tables : list sfi_table) (stubs : list (string * list line)) : bool :=
  let tbl_cnt :=
    fold_left (fun m t => sm_add (st_name t) (Z.of_nat (length (st_entries t))) m) tables sm_empty in
  let step acc p :=
    let '(ok, seen_main, seen_m) := acc in
    if negb ok then acc
    else
      let '(nm, body) := p in
      match sm_find nm seen_m with
      | Some true => (false, seen_main, seen_m)
      | _ =>
          let seen_m' := sm_add nm true seen_m in
          if String.eqb nm "anf_main"%string then
            (list_eqb ins_line_eqb body (expected_c_main_body poolw), true, seen_m')
          else if str_prefix "anf_apply"%string nm then
            match parse_nat_dec (str_drop 9 nm) with
            | Some n =>
                if (1 <=? n)%nat && (n <=? 16)%nat then
                  let tname := ("anf_fns" ++ decimal (Z.of_nat n))%string in
                  match sm_find tname tbl_cnt with
                  | Some cnt => (check_c_apply_body n cnt body, seen_main, seen_m')
                  | None => (false, seen_main, seen_m')
                  end
                else (false, seen_main, seen_m')
            | None => (false, seen_main, seen_m')
            end
          else (false, seen_main, seen_m')
      end in
  let '(ok, seen_main, _) := fold_left step stubs (true, false, sm_empty) in
  ok && seen_main.

Definition decode_sfi_lines (ls : list line) : option sfi_prog :=
  let init := mkda DSecNone None [] [] None None [] DRoNone [] in
  let fix run (st : dec_acc) (l : list line) : option dec_acc :=
    match l with
    | [] => Some (flush_da_tbl (flush_da_fn st))
    | x :: r =>
        match step_line st x with
        | Some st' => run st' r
        | None => None
        end
    end in
  match run init ls with
  | None => None
  | Some st =>
      match da_trap st, rodata_pool_words (da_rodata st) with
      | Some [Ins "ud2"%string None []], Some poolw =>
          let tables := rev (da_tables st) in
          let stubs := rev (da_stubs st) in
          if negb (bss_ok (rev (da_bss st)) && stubs_ok poolw tables stubs) then None
          else
          let raw_funcs := rev (da_funcs st) in
          let assembled :=
            rev (fold_left (fun acc p => (fst p, assemble_func_lines (snd p)) :: acc) raw_funcs []) in
          let tbl_m := fold_left (fun m t => sm_add (st_name t) (st_arity t) m) tables sm_empty in
          let pinned_0 := sm_add "anf_run"%string true sm_empty in
          let ar_0 := sm_add "anf_run"%string 0%nat sm_empty in
          let '(pinned, ar_1) :=
            fold_left (fun acc t =>
                         fold_left (fun a fn =>
                                      (sm_add fn true (fst a), sm_add fn (st_arity t) (snd a)))
                                   (st_entries t) acc)
                      tables (pinned_0, ar_0) in
          let '(frames_m, roots_m, ar_2) :=
            fold_left (fun acc p =>
                         let '(fm, rm, am) := acc in
                         let '(nm, code) := p in
                         let fr := infer_frame_code code in
                         let rt := infer_roots_code code in
                         let am' :=
                           match sm_find nm pinned with
                           | Some true => am
                           | _ => sm_add nm (infer_stack_arity_code fr code) am
                           end in
                         (sm_add nm fr fm, sm_add nm rt rm, am'))
                      assembled (sm_empty, sm_empty, ar_1) in
          let fix ar_fix (fuel : nat) (am : smap nat) : smap nat :=
            match fuel with
            | O => am
            | S fuel' =>
                let '(am', ch) :=
                  fold_left (fun acc p =>
                               let '(m, c) := acc in
                               let '(nm, code) := p in
                               match sm_find nm pinned with
                               | Some true => (m, c)
                               | _ =>
                                   let cur := match sm_find nm m with Some a => a | None => 0%nat end in
                                   let nw := Nat.max cur (mask_to_arity (live_in_arg_mask m tbl_m code)) in
                                   if (cur <? nw)%nat then (sm_add nm nw m, true) else (m, c)
                               end) assembled (am, false) in
                if ch then ar_fix fuel' am' else am'
            end in
          let ar_final := ar_fix 16%nat ar_2 in
          let funcs :=
            rev (fold_left (fun acc p =>
                              let '(nm, code) := p in
                              let ar := match sm_find nm ar_final with Some a => a | None => 0%nat end in
                              let fr := match sm_find nm frames_m with Some x => x | None => 0 end in
                              let rt := match sm_find nm roots_m with Some x => x | None => 0 end in
                              mksf nm ar fr rt code :: acc) assembled []) in
          if existsb (fun f => String.eqb (sf_name f) "anf_run"%string && (sf_arity f =? 0)%nat) funcs then
            Some (mksp funcs tables sfi_runtime_allowlist)
          else None
      | _, _ => None
      end
  end.

(** ## Certified ELF Shared-Object Pipeline *)

(** Decode structured [Asm.line]s, check them with the Rocq-proved
    verifier [AnfSfiValid.sfi_valid], assemble the exact same lines via
    [Backend.Encode.encode_lines], and link them into a loadable ELF
    shared object via [Backend.Elf.so_image]. *)
Definition verify_and_encode_so (ls : list line) : list Z + string :=
  match decode_sfi_lines ls with
  | None => inr "SFI decode failed"%string
  | Some prog =>
      if negb (sfi_valid prog) then inr "SFI verification rejected module"%string
      else
        match encode_lines false ls with
        | inr why => inr ("Encode.encode_lines failed: " ++ why)%string
        | inl ob =>
            match so_image ob with
            | inr why => inr ("Elf.so_image failed: " ++ why)%string
            | inl bs => inl bs
            end
        end
  end.
