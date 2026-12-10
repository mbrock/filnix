(** Running arena-confined functional code natively inside a Fil-C process
    requires a concrete machine model that captures control flow, stack
    frames, and read-only dispatch tables. This module defines the typed
    x86-64 instruction set, sandbox layout, and small-step operational
    semantics used to verify native SFI modules emitted by [SfiEmit.v].

    It reuses the word arithmetic of [Backend.Amd64Word] and the
    little-endian byte memory of [Backend.Amd64Memory], extending them with
    direct and indirect calls, returns, conditional branches, a concrete
    call stack in memory, and `.data.rel.ro` dispatch tables. Every
    unmodeled instruction maps to [IBad], which steps to [StepFault] so
    that the soundness proof covers every instruction that can execute. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Maps.
From Backend Require Import Amd64Word Amd64Memory.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Registers and Conditions *)

(** The sixteen general-purpose 64-bit registers of x86-64. *)
Inductive gpr : Type :=
| RAx | RBx | RCx | RDx | RSi | RDi | RBp | RSp
| R8  | R9  | R10 | R11 | R12 | R13 | R14 | R15.

Definition gpr_eqb (a b : gpr) : bool :=
  match a, b with
  | RAx, RAx | RBx, RBx | RCx, RCx | RDx, RDx
  | RSi, RSi | RDi, RDi | RBp, RBp | RSp, RSp
  | R8, R8   | R9, R9   | R10, R10 | R11, R11
  | R12, R12 | R13, R13 | R14, R14 | R15, R15 => true
  | _, _ => false
  end.

Lemma gpr_eqb_eq : forall a b, gpr_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; split; intro H; try reflexivity; try discriminate; auto. Qed.

Lemma gpr_eqb_refl : forall a, gpr_eqb a a = true.
Proof. destruct a; reflexivity. Qed.

Definition all_gprs : list gpr :=
  [RAx; RBx; RCx; RDx; RSi; RDi; RBp; RSp; R8; R9; R10; R11; R12; R13; R14; R15].

Definition gpr_arg (i : nat) : option gpr :=
  match i with
  | 0%nat => Some RDi
  | 1%nat => Some RSi
  | 2%nat => Some RDx
  | 3%nat => Some RCx
  | 4%nat => Some R8
  | 5%nat => Some R9
  | _ => None
  end.

(** Condition suffixes used by `setcc` and `jcc`. *)
Inductive cond : Type :=
| CE | CNE | CL | CLE | CG | CGE | CB | CBE | CA | CAE.

Definition cond_eqb (a b : cond) : bool :=
  match a, b with
  | CE, CE | CNE, CNE | CL, CL | CLE, CLE | CG, CG
  | CGE, CGE | CB, CB | CBE, CBE | CA, CA | CAE, CAE => true
  | _, _ => false
  end.

(** 32-bit ALU operations. *)
Inductive alu32 : Type :=
| AluAdd | AluSub | AluMul | AluAnd | AluOr | AluXor | AluShl | AluShr.

(** ## Operands and Instructions *)

(** An immediate or a general-purpose register (read at 32 bits). *)
Inductive imm_or_reg : Type :=
| IRImm (k : Z)
| IRReg (r : gpr).

(** A 32-bit source operand: immediate, register, stack slot, shadow root,
    or arena load `disp(%r14, %idx, 2)`. *)
Inductive op32 : Type :=
| O32Imm (k : Z)
| O32Reg (r : gpr)
| O32Stack (off : Z)
| O32Root (off : Z)
| O32Arena (disp : Z) (idx : gpr).

(** A jump target inside the current function or the shared trap stub. *)
Inductive target : Type :=
| TLocal (pc : nat)
| TTrap.

(** One typed x86-64 instruction inside a sandboxed ANF function. *)
Inductive sfi_ins : Type :=
| IMov32 (src : op32) (dst : gpr)
| ILea32DoubleR12 (dst : gpr)
| IAlu32 (op : alu32) (src : op32) (dst : gpr)
| IImul32Imm (k : Z) (src dst : gpr)
| INeg32 (dst : gpr)
| ISetccAl (cc : cond)
| IMovzblAl (dst : gpr)
| IStoreStack32 (src : imm_or_reg) (off : Z)
| IStoreRoot32 (src : imm_or_reg) (off : Z)
| IStoreArena32 (src : imm_or_reg) (disp : Z) (idx : gpr)
| ICmp32 (rhs lhs : op32)
| ITest32 (rhs lhs : imm_or_reg)
| ISubRsp (n : Z)
| IAddRsp (n : Z)
| ICmpStackLimit
| ILeaRoot (off : Z) (dst : gpr)
| ICmpRootsLimit
| IAddR15 (n : Z)
| ISubR15 (n : Z)
| IMovR14Rdi
| IMovR15Rsi
| ILeaTable (tbl : string)
| ILoadTableInd
| IJmp (tgt : target)
| IJcc (cc : cond) (tgt : target)
| ITailDirect (fn : string)
| ITailInd
| ICallDirect (fn : string)
| ICallRt (sym : string)
| ICallInd
| IRet
| IUd2
| IBad.

(** ## Programs and Dispatch Tables *)

(** One sandboxed function: its symbol name, parameter count, declared
    stack frame size [sf_frame] and shadow-root budget [sf_roots], and
    its flat instruction sequence indexed from PC 0. *)
Record sfi_func := mksf {
  sf_name : string;
  sf_arity : nat;
  sf_frame : Z;
  sf_roots : Z;
  sf_code : list sfi_ins
}.

(** A read-only indirect-call dispatch table in `.data.rel.ro`: its symbol
    name, common arity of all entries, and target function names. *)
Record sfi_table := mkstbl {
  st_name : string;
  st_arity : nat;
  st_entries : list string
}.

(** An allowlisted runtime helper signature records the helper's symbol
    name and whether it may trigger a minor collection, which requires
    four bytes at `rp[0]` for `young_idx`. *)
Record rt_entry := mkrte {
  rt_sym : string;
  rt_collects : bool
}.

(** A complete sandboxed module to be verified. *)
Record sfi_prog := mksp {
  sp_funcs : list sfi_func;
  sp_tables : list sfi_table;
  sp_rt : list rt_entry
}.

Definition find_func (p : sfi_prog) (name : string) : option sfi_func :=
  find (fun f => String.eqb (sf_name f) name) (sp_funcs p).

Definition find_table (p : sfi_prog) (name : string) : option sfi_table :=
  find (fun t => String.eqb (st_name t) name) (sp_tables p).

Definition find_rt (p : sfi_prog) (sym : string) : option rt_entry :=
  find (fun e => String.eqb (rt_sym e) sym) (sp_rt p).

(** ## Sandbox Memory Layout and Code Addresses *)

(** Fixed address layout of one sandbox invocation. Every code address,
    dispatch table, and sandboxed memory slice sits in disjoint regions
    below 2^48. *)
Record sandbox_cfg := mkcfg {
  cfg_arena_base : Z;
  cfg_roots_base : Z;
  cfg_roots_limit : Z;
  cfg_stack_limit : Z;
  cfg_stack_top : Z;
  cfg_table_addr : string -> option Z;
  cfg_code_addr : string -> option Z;
  cfg_ret_code : option (string * nat) -> Z
}.

(** The arena spans 8 GiB + 4 KiB (`2^33 + 4096` bytes). *)
Definition arena_bytes : Z := 2 ^ 33 + 4096.

(** Maximum frame size and shadow-root slice per function (1 MiB), chosen
    so `rsp - frame` and `rp + 4 * roots` cannot wrap around 64 bits. *)
Definition max_frame_bytes : Z := 2 ^ 20.
Definition max_root_bytes : Z := 2 ^ 20.

(** Membership predicates for the three sandboxed regions. *)
Definition in_arena (cfg : sandbox_cfg) (a : Z) : Prop :=
  cfg_arena_base cfg <= a /\ a < cfg_arena_base cfg + arena_bytes.

Definition in_roots (cfg : sandbox_cfg) (a : Z) : Prop :=
  cfg_roots_base cfg <= a /\ a < cfg_roots_limit cfg.

Definition in_stack (cfg : sandbox_cfg) (a : Z) : Prop :=
  cfg_stack_limit cfg <= a /\ a < cfg_stack_top cfg.

Definition in_sandbox (cfg : sandbox_cfg) (a : Z) : Prop :=
  in_arena cfg a \/ in_roots cfg a \/ in_stack cfg a.

(** A valid sandbox configuration: aligned, non-wrapping, disjoint
    regions, injective return encodings, and tables mapped outside the
    writable sandbox. *)
Record cfg_wf (cfg : sandbox_cfg) (p : sfi_prog) : Prop := mkcfgwf {
  wf_arena_range : 0 < cfg_arena_base cfg /\ cfg_arena_base cfg + arena_bytes < 2 ^ 48;
  wf_roots_range : 0 < cfg_roots_base cfg /\ cfg_roots_base cfg <= cfg_roots_limit cfg /\
                   cfg_roots_limit cfg + max_root_bytes < 2 ^ 48;
  wf_roots_align : cfg_roots_base cfg mod 4 = 0 /\ cfg_roots_limit cfg mod 4 = 0;
  wf_stack_range : max_frame_bytes <= cfg_stack_limit cfg /\
                   cfg_stack_limit cfg <= cfg_stack_top cfg /\
                   cfg_stack_top cfg < 2 ^ 48;
  wf_stack_align : cfg_stack_limit cfg mod 8 = 0 /\ cfg_stack_top cfg mod 8 = 0;
  wf_disj_ar : cfg_arena_base cfg + arena_bytes <= cfg_roots_base cfg \/
               cfg_roots_limit cfg <= cfg_arena_base cfg;
  wf_disj_as : cfg_arena_base cfg + arena_bytes <= cfg_stack_limit cfg \/
               cfg_stack_top cfg <= cfg_arena_base cfg;
  wf_disj_rs : cfg_roots_limit cfg <= cfg_stack_limit cfg \/
               cfg_stack_top cfg <= cfg_roots_base cfg;
  wf_ret_enc_range : forall loc, 0 <= cfg_ret_code cfg loc < 2 ^ 64;
  wf_ret_enc_inj : forall l1 l2, cfg_ret_code cfg l1 = cfg_ret_code cfg l2 -> l1 = l2;
  wf_code_inj : forall f1 f2 addr,
      cfg_code_addr cfg f1 = Some addr ->
      cfg_code_addr cfg f2 = Some addr -> f1 = f2;
  wf_code_range : forall f addr,
      cfg_code_addr cfg f = Some addr -> 0 <= addr < 2 ^ 64;
  wf_code_present : forall f, In f (sp_funcs p) -> exists addr, cfg_code_addr cfg (sf_name f) = Some addr;
  wf_tables_present : forall t, In t (sp_tables p) ->
      exists base, cfg_table_addr cfg (st_name t) = Some base /\
                   0 < base /\ base + 8 * Z.of_nat (length (st_entries t)) < 2 ^ 48 /\
                   (forall a, base <= a < base + 8 * Z.of_nat (length (st_entries t)) ->
                              ~ in_sandbox cfg a)
}.

(** ## Machine State and Operational Semantics *)

Record sfi_flags := mkflags {
  fl_zf : bool;
  fl_cf : bool;
  fl_sf : bool;
  fl_of : bool
}.

Definition eval_cond (c : cond) (fl : sfi_flags) : bool :=
  match c with
  | CE  => fl_zf fl
  | CNE => negb (fl_zf fl)
  | CB  => fl_cf fl
  | CBE => fl_cf fl || fl_zf fl
  | CA  => negb (fl_cf fl) && negb (fl_zf fl)
  | CAE => negb (fl_cf fl)
  | CL  => xorb (fl_sf fl) (fl_of fl)
  | CLE => fl_zf fl || xorb (fl_sf fl) (fl_of fl)
  | CG  => negb (fl_zf fl) && negb (xorb (fl_sf fl) (fl_of fl))
  | CGE => negb (xorb (fl_sf fl) (fl_of fl))
  end.

Definition flags_cmp (z : size) (lhs rhs : Z) : sfi_flags :=
  let l := wrap z lhs in
  let r := wrap z rhs in
  let d := wrap z (l - r) in
  let sl := sign_bit z l in
  let sr := sign_bit z r in
  let sd := sign_bit z d in
  mkflags (d =? 0) (l <? r) sd (xorb sl sr && negb (Bool.eqb sl sd)).

Definition flags_test (z : size) (lhs rhs : Z) : sfi_flags :=
  let v := Z.land (wrap z lhs) (wrap z rhs) in
  mkflags (v =? 0) false (sign_bit z v) false.

Definition reg_set (regs : gpr -> Z) (r : gpr) (v : Z) : gpr -> Z :=
  fun r' => if gpr_eqb r r' then wrap S64 v else regs r'.

Definition reg_set32 (regs : gpr -> Z) (r : gpr) (v : Z) : gpr -> Z :=
  reg_set regs r (wrap S32 v).

(** Concrete machine state. [st_mapped] records which addresses are
    mapped in the host address space; [st_frames] is a ghost call stack
    recording `(ret_slot_addr, ret_pc, caller_rp, caller_frame_size)` for
    proving return-address integrity against concrete memory. *)
Record sfi_state := mkst {
  st_fn : string;
  st_pc : nat;
  st_regs : gpr -> Z;
  st_flags : sfi_flags;
  st_mem : byte_map;
  st_mapped : Z -> bool
}.

(** Read a 32-bit operand; returns [None] on an unmapped memory access. *)
Definition eval_op32 (s : sfi_state) (o : op32) : option Z :=
  match o with
  | O32Imm k => Some (wrap S32 k)
  | O32Reg r => Some (wrap S32 (st_regs s r))
  | O32Stack off =>
      let a := wrap S64 (st_regs s RSp + off) in
      if all_mapped 4%nat (st_mapped s) a then Some (read_at S32 (st_mem s) a) else None
  | O32Root off =>
      let a := wrap S64 (st_regs s R15 + off) in
      if all_mapped 4%nat (st_mapped s) a then Some (read_at S32 (st_mem s) a) else None
  | O32Arena disp idx =>
      let a := wrap S64 (st_regs s R14 + 2 * st_regs s idx + disp) in
      if all_mapped 4%nat (st_mapped s) a then Some (read_at S32 (st_mem s) a) else None
  end.

Definition eval_ir (s : sfi_state) (o : imm_or_reg) : Z :=
  match o with
  | IRImm k => wrap S32 k
  | IRReg r => wrap S32 (st_regs s r)
  end.

Definition eval_alu32 (op : alu32) (lhs rhs : Z) : Z :=
  let l := wrap S32 lhs in
  let r := wrap S32 rhs in
  match op with
  | AluAdd => wrap S32 (l + r)
  | AluSub => wrap S32 (l - r)
  | AluMul => wrap S32 (l * r)
  | AluAnd => wrap S32 (Z.land l r)
  | AluOr  => wrap S32 (Z.lor l r)
  | AluXor => wrap S32 (Z.lxor l r)
  | AluShl => wrap S32 (Z.shiftl l (r mod 32))
  | AluShr => wrap S32 (Z.shiftr l (r mod 32))
  end.

(** Outcome of one step of the SFI x86-64 machine. *)
Inductive step_res : Type :=
| StepOk (s' : sfi_state)
| StepRtCall (sym : string) (collects : bool) (next_fn : string) (next_pc : nat) (s_call : sfi_state)
| StepTrap
| StepHalt (ret_val : Z) (s_end : sfi_state)
| StepFault.

(** Look up the function name whose code address is [addr]. *)
Definition resolve_code_addr (cfg : sandbox_cfg) (p : sfi_prog) (addr : Z) : option string :=
  match find (fun f => match cfg_code_addr cfg (sf_name f) with
                       | Some a => a =? addr
                       | None => false
                       end) (sp_funcs p) with
  | Some f => Some (sf_name f)
  | None => None
  end.

Fixpoint decode_pcs (cfg : sandbox_cfg) (fn : string) (w : Z) (n : nat) : option (option (string * nat)) :=
  match n with
  | O => None
  | S n' =>
      if w =? cfg_ret_code cfg (Some (fn, n')) then Some (Some (fn, n'))
      else decode_pcs cfg fn w n'
  end.

Fixpoint decode_funcs (cfg : sandbox_cfg) (w : Z) (fs : list sfi_func) : option (option (string * nat)) :=
  match fs with
  | [] => None
  | f :: fs' =>
      match decode_pcs cfg (sf_name f) w (S (length (sf_code f))) with
      | Some r => Some r
      | None => decode_funcs cfg w fs'
      end
  end.

(** Decode a 64-bit return address stored on the stack. *)
Definition decode_ret (cfg : sandbox_cfg) (p : sfi_prog) (w : Z) : option (option (string * nat)) :=
  if w =? cfg_ret_code cfg None then Some None
  else decode_funcs cfg w (sp_funcs p).

(** Execute a single instruction at `(st_fn s, st_pc s)`. *)
Definition sfi_step (cfg : sandbox_cfg) (p : sfi_prog) (s : sfi_state) : step_res :=
  match find_func p (st_fn s) with
  | None => StepFault
  | Some f =>
      match nth_error (sf_code f) (st_pc s) with
      | None => StepFault
      | Some ins =>
          let next_s regs fl mem :=
            StepOk (mkst (st_fn s) (S (st_pc s)) regs fl mem (st_mapped s)) in
          match ins with
          | IMov32 src dst =>
              match eval_op32 s src with
              | None => StepFault
              | Some v => next_s (reg_set32 (st_regs s) dst v) (st_flags s) (st_mem s)
              end
          | ILea32DoubleR12 dst =>
              let v := wrap S32 (2 * st_regs s R12) in
              next_s (reg_set32 (st_regs s) dst v) (st_flags s) (st_mem s)
          | IAlu32 op src dst =>
              match eval_op32 s src with
              | None => StepFault
              | Some v =>
                  let res := eval_alu32 op (st_regs s dst) v in
                  next_s (reg_set32 (st_regs s) dst res) (st_flags s) (st_mem s)
              end
          | IImul32Imm k src dst =>
              let res := wrap S32 (wrap S32 (st_regs s src) * wrap S32 k) in
              next_s (reg_set32 (st_regs s) dst res) (st_flags s) (st_mem s)
          | INeg32 dst =>
              let res := wrap S32 (- wrap S32 (st_regs s dst)) in
              next_s (reg_set32 (st_regs s) dst res) (st_flags s) (st_mem s)
          | ISetccAl cc =>
              let b := if eval_cond cc (st_flags s) then 1 else 0 in
              let old := st_regs s RAx in
              let nw := (old - (old mod 256)) + b in
              next_s (reg_set (st_regs s) RAx nw) (st_flags s) (st_mem s)
          | IMovzblAl dst =>
              let b := st_regs s RAx mod 256 in
              next_s (reg_set32 (st_regs s) dst b) (st_flags s) (st_mem s)
          | IStoreStack32 src off =>
              let a := wrap S64 (st_regs s RSp + off) in
              if all_mapped 4%nat (st_mapped s) a then
                next_s (st_regs s) (st_flags s) (write_at S32 (st_mem s) a (eval_ir s src))
              else StepFault
          | IStoreRoot32 src off =>
              let a := wrap S64 (st_regs s R15 + off) in
              if all_mapped 4%nat (st_mapped s) a then
                next_s (st_regs s) (st_flags s) (write_at S32 (st_mem s) a (eval_ir s src))
              else StepFault
          | IStoreArena32 src disp idx =>
              let a := wrap S64 (st_regs s R14 + 2 * st_regs s idx + disp) in
              if all_mapped 4%nat (st_mapped s) a then
                next_s (st_regs s) (st_flags s) (write_at S32 (st_mem s) a (eval_ir s src))
              else StepFault
          | ICmp32 rhs lhs =>
              match eval_op32 s rhs, eval_op32 s lhs with
              | Some r, Some l => next_s (st_regs s) (flags_cmp S32 l r) (st_mem s)
              | _, _ => StepFault
              end
          | ITest32 rhs lhs =>
              next_s (st_regs s) (flags_test S32 (eval_ir s lhs) (eval_ir s rhs)) (st_mem s)
          | ISubRsp n =>
              next_s (reg_set (st_regs s) RSp (st_regs s RSp - n)) (st_flags s) (st_mem s)
          | IAddRsp n =>
              next_s (reg_set (st_regs s) RSp (st_regs s RSp + n)) (st_flags s) (st_mem s)
          | ICmpStackLimit =>
              next_s (st_regs s) (flags_cmp S64 (st_regs s RSp) (cfg_stack_limit cfg)) (st_mem s)
          | ILeaRoot off dst =>
              next_s (reg_set (st_regs s) dst (st_regs s R15 + off)) (st_flags s) (st_mem s)
          | ICmpRootsLimit =>
              next_s (st_regs s) (flags_cmp S64 (st_regs s RAx) (cfg_roots_limit cfg)) (st_mem s)
          | IAddR15 n =>
              next_s (reg_set (st_regs s) R15 (st_regs s R15 + n)) (st_flags s) (st_mem s)
          | ISubR15 n =>
              next_s (reg_set (st_regs s) R15 (st_regs s R15 - n)) (st_flags s) (st_mem s)
          | IMovR14Rdi =>
              next_s (reg_set (st_regs s) RDi (st_regs s R14)) (st_flags s) (st_mem s)
          | IMovR15Rsi =>
              next_s (reg_set (st_regs s) RSi (st_regs s R15)) (st_flags s) (st_mem s)
          | ILeaTable tbl =>
              match cfg_table_addr cfg tbl with
              | None => StepFault
              | Some a => next_s (reg_set (st_regs s) RBp a) (st_flags s) (st_mem s)
              end
          | ILoadTableInd =>
              let a := wrap S64 (st_regs s RBp + 4 * st_regs s RAx) in
              if all_mapped 8%nat (st_mapped s) a then
                let v := read_at S64 (st_mem s) a in
                next_s (reg_set (st_regs s) RBp v) (st_flags s) (st_mem s)
              else StepFault
          | IJmp TTrap => StepTrap
          | IJmp (TLocal pc') =>
              StepOk (mkst (st_fn s) pc' (st_regs s) (st_flags s) (st_mem s) (st_mapped s))
          | IJcc cc tgt =>
              if eval_cond cc (st_flags s) then
                match tgt with
                | TTrap => StepTrap
                | TLocal pc' =>
                    StepOk (mkst (st_fn s) pc' (st_regs s) (st_flags s) (st_mem s) (st_mapped s))
                end
              else next_s (st_regs s) (st_flags s) (st_mem s)
          | ITailDirect fn =>
              match find_func p fn with
              | None => StepFault
              | Some _ => StepOk (mkst fn 0%nat (st_regs s) (st_flags s) (st_mem s) (st_mapped s))
              end
          | ITailInd =>
              match resolve_code_addr cfg p (st_regs s RBp) with
              | None => StepFault
              | Some fn => StepOk (mkst fn 0%nat (st_regs s) (st_flags s) (st_mem s) (st_mapped s))
              end
          | ICallDirect fn =>
              match find_func p fn with
              | None => StepFault
              | Some _ =>
                  let new_sp := wrap S64 (st_regs s RSp - 8) in
                  if all_mapped 8%nat (st_mapped s) new_sp then
                    let ret_w := cfg_ret_code cfg (Some (st_fn s, S (st_pc s))) in
                    let mem' := write_at S64 (st_mem s) new_sp ret_w in
                    StepOk (mkst fn 0%nat (reg_set (st_regs s) RSp new_sp) (st_flags s) mem' (st_mapped s))
                  else StepFault
              end
          | ICallInd =>
              match resolve_code_addr cfg p (st_regs s RBp) with
              | None => StepFault
              | Some fn =>
                  let new_sp := wrap S64 (st_regs s RSp - 8) in
                  if all_mapped 8%nat (st_mapped s) new_sp then
                    let ret_w := cfg_ret_code cfg (Some (st_fn s, S (st_pc s))) in
                    let mem' := write_at S64 (st_mem s) new_sp ret_w in
                    StepOk (mkst fn 0%nat (reg_set (st_regs s) RSp new_sp) (st_flags s) mem' (st_mapped s))
                  else StepFault
              end
          | ICallRt sym =>
              match find_rt p sym with
              | None => StepFault
              | Some rte => StepRtCall sym (rt_collects rte) (st_fn s) (S (st_pc s)) s
              end
          | IRet =>
              let sp := st_regs s RSp in
              if all_mapped 8%nat (st_mapped s) sp then
                let ret_w := read_at S64 (st_mem s) sp in
                let new_sp := wrap S64 (sp + 8) in
                match decode_ret cfg p ret_w with
                | None => StepFault
                | Some None =>
                    StepHalt (wrap S32 (st_regs s RAx))
                             (mkst (st_fn s) (st_pc s) (reg_set (st_regs s) RSp new_sp) (st_flags s) (st_mem s) (st_mapped s))
                | Some (Some (fn', pc')) =>
                    StepOk (mkst fn' pc' (reg_set (st_regs s) RSp new_sp) (st_flags s) (st_mem s) (st_mapped s))
                end
              else StepFault
          | IUd2 => StepTrap
          | IBad => StepFault
          end
      end
  end.
