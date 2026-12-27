(** A pointer store saves the shadow array in the frame
    before it can call the marking barrier. The store reloads
    the destination and this array before writing either word.
    We recover the exact values read by the machine, including
    the address used for a spill before we know whether the
    frame has its intended layout. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks Amd64Flow Amd64Reload
  Amd64Procedure Amd64ProcedureFlow Amd64LoopGuard Amd64LoopOperand Amd64LoopAttempt
  Amd64AtomicAttempt Amd64StackAtomic Amd64LoopPointerAtomic Amd64LoopPointerReload
  Amd64NativeReuseSetup Amd64NativeReuseFlight.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The saved array

    The reload reads a word at a fixed displacement from
    the frame pointer. If the slot is missing or the word
    is unmapped, the machine cannot reach the next line. *)

Lemma arrived_aux rt hs entry code s pc cx n t :
  let body := slot_load cx KAux "rdx" in
  placed_at code pc body ->
  arrives rt hs entry code s n (pc + List.length body) t ->
  exists k u,
    n = k + List.length body /\ arrives rt hs entry code s k pc u /\
    reuse_slot cx KAux u = Some (get_reg S64 RDX t) /\
    get_reg S64 RAX t = get_reg S64 RAX u /\ get_reg S64 RCX t = get_reg S64 RCX u.
Proof.
  intros body Here Seen.
  assert (Shape : Forall instruction_only body /\ Forall shared_line body).
  { unfold body, slot_load, with_slot. destruct (slot cx KAux).
    all: split; [repeat constructor|constructor; [intros rt' h s'; reflexivity|constructor]]. }
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Here (proj1 Shape) (proj2 Shape) Seen)
    as (k & u & Count & At & Run).
  exists k,u. split; [exact Count|]. split; [exact At|].
  unfold body, slot_load, with_slot in Run. unfold reuse_slot.
  destruct (slot cx KAux) as [off|]; [|discriminate].
  unfold run_flow in Run. cbn [forward] in Run. unfold flow_step in Run.
  cbn [check_step extra_step ins mem reg] in Run.
  change (decode_line _) with (decode_move S64 (mem (-off) "rbp") (reg "rdx")) in Run.
  unfold decode_move in Run.
  change (memory_operand (mem _ _)) with
    (if fits_signed S32 (-off) then Some (slot_operand off) else None) in Run.
  destruct (fits_signed S32 (-off)); [|discriminate].
  change (memory_operand (reg "rdx")) with (@None address) in Run.
  change (sized_register S64 (reg "rdx")) with (Some RDX) in Run.
  cbn [step] in Run. destruct (accessible _ _ _) in Run; [|discriminate].
  injection Run as <-. split; [|now split].
  rewrite get_set_reg_same by reflexivity. now rewrite wrap_small by apply read_at_range.
Qed.

Definition compute_offset :=
  [ins "mov" "q" [reg "rax"; reg "r8"]; ins "sub" "q" [reg "rcx"; reg "r8"]].

Lemma arrived_offset rt hs entry code s pc n t :
  placed_at code pc compute_offset ->
  arrives rt hs entry code s n (pc + List.length compute_offset) t ->
  exists k u,
    n = k + List.length compute_offset /\ arrives rt hs entry code s k pc u /\
    ready_to_write (get_reg S64 RAX u) (get_reg S64 RCX u) (get_reg S64 RDX u) t.
Proof.
  intros Here Seen.
  assert (Inst : Forall instruction_only compute_offset) by repeat constructor.
  assert (Shared : Forall shared_line compute_offset)
    by (repeat first [apply Forall_cons|apply Forall_nil]; intros rt2 h s2; reflexivity).
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Here Inst Shared Seen)
    as (k & u & Count & At & Run).
  exists k,u. split; [exact Count|]. split; [exact At|].
  destruct (Amd64Reload.reload_offset u _ _ (flags_from hs k pc) eq_refl eq_refl)
    as (v & Check & Delta & Same & _).
  unfold compute_offset in Run. rewrite (checked_flow _ _ _ _ _ Check) in Run.
  injection Run as ->. unfold ready_to_write.
  split; [|split; [|split; [|exact Delta]]].
  all: unfold get_reg; now rewrite Same by discriminate.
Qed.

(** ## The destination after the reload

    The address comes from a register, a spill or a constant.
    The [[lower]] word comes from the root slot or is zero for a
    constant. A global with no lower cannot reach this point. *)

Definition write_reload em p :=
  pointer_reuse_setup em p 0 ++ slot_load (reuse_context em) KAux "rdx" ++ compute_offset.

Lemma reload_frame em p : address_path RBP (pointer_reuse_setup em p 0) RBP.
Proof.
  unfold pointer_reuse_setup.
  destruct em as [rc|cx].
  - apply (path_load _ _ _ "a" RAX); [auto|reflexivity|reflexivity|discriminate|].
    apply (Amd64LoopPointerAtomic.path_lower rc _ _ RCX); [reflexivity|discriminate|constructor].
  - apply (Amd64StackAtomic.stack_load_path _ _ _ "a" RAX);
      [auto|reflexivity|reflexivity|discriminate|].
    apply (Amd64StackAtomic.stack_lower_path _ _ _ RCX); [reflexivity|discriminate|constructor].
Qed.

Lemma reuse_word_zero rt em p s a :
  reuse_word rt em p s = Some a -> raw_address a 0 = a.
Proof.
  unfold reuse_word, raw_address. rewrite Z.add_0_r.
  change ((a mod 2 ^ 64)%Z) with (wrap S64 a).
  destruct p as [n|i|g].
  - destruct (reuse_reg em (Tmp n)) as [r|].
    + injection 1 as <-. apply wrap_small, get_reg_range.
    + unfold reuse_slot. destruct (slot _ _); [|discriminate].
      injection 1 as <-. apply wrap_small, read_at_range.
  - injection 1 as <-. apply wrap_wrap.
  - destruct (symbol_address _ _); [|discriminate]. injection 1 as <-. apply wrap_wrap.
Qed.

Definition reloaded_words rt em p u t :=
  let cx := reuse_context em in
  reuse_word rt em p u = Some (get_reg S64 RAX t) /\
  reuse_root cx p u = Some (get_reg S64 RCX t) /\
  reuse_slot cx KAux u = Some (get_reg S64 RDX t) /\
  get_reg S64 R8 t = wrap S64 (get_reg S64 RAX t - get_reg S64 RCX t).

Theorem arrived_reload rt hs entry code s pc em p n t :
  let body := write_reload em p in
  placed_at code pc body ->
  arrives rt hs entry code s n (pc + List.length body) t ->
  exists k u,
    n = k + List.length body /\ arrives rt hs entry code s k pc u /\
    reloaded_words rt em p u t.
Proof.
  intros body Here Seen.
  unfold body, write_reload in Here, Seen.
  destruct (placed_split _ _ _ _ Here) as [Pair Both].
  destruct (placed_split _ _ _ _ Both) as [Aux Diff].
  rewrite !List.length_app, !Nat.add_assoc in Seen.
  destruct (arrived_offset _ _ _ _ _ _ _ _ Diff Seen)
    as (l & w & Len3 & Last & Addr & Base & Array & Delta).
  destruct (arrived_aux _ _ _ _ _ _ _ _ _ Aux Last)
    as (j & v & Len2 & Prev & Slot & A & B).
  destruct (arrival_reuse_pointer _ _ _ _ _ _ _ _ _ _ _ Pair Prev)
    as (k & u & a & Len1 & At & Value & Address & Root & Bytes & Map).
  pose proof (Amd64NativeReuseFlight.move_register _ _ _ _ _ _ _ _ _ _ _ _
    (reload_frame em p) Pair Prev Len1 At) as Frame.
  exists k,u. split; [unfold body, write_reload; rewrite !List.length_app; lia|].
  split; [exact At|]. unfold reloaded_words.
  rewrite Addr, Base, Array. split; [now rewrite A, Address, (reuse_word_zero _ _ _ _ _ Value)|].
  split; [now rewrite B|]. split; [|exact Delta].
  unfold reuse_slot, slot_operand, effective_address in Slot |- *.
  cbn [address_base address_displacement] in Slot |- *. now rewrite Bytes, Frame in Slot.
Qed.
