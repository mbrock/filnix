(** A native function can take a [[capability|pointer]] as two arguments.
    The prologue stores the [[lower]] word on the stack and keeps
    the address in a register. We follow the instructions through
    the stack limit test and prove what the first block receives.
    We also locate every byte the prologue may have changed. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Guarded
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64LoopPredecessor Amd64LoopPointerEntry Amd64NativePolicy
  Amd64NativeHeader Amd64NativeRenew Amd64NativeTransfer Amd64NativeReadBack
  Amd64NativeReuseExample.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## A prologue for one pointer

    The stack pointer changes twice, first on the push and then
    on the subtraction. The frame pointer stays at the address
    of the saved word. The two spill offsets are relative to that
    address and can differ between functions. *)

Record entry_layout := entry_layout_of {
  allocation : Z;
  thread_at : Z;
  lower_at : Z;
  block_name : string
}.

Definition reserve layout :=
  ins "sub" "q" [OImm (ELit (LInt (allocation layout)));reg "rsp"].
Definition spill_root d r := ins "mov" "q" [reg r;mem d "rbp"].

Definition entry_lines layout :=
  [ins "push" "q" [reg "rbp"];
   ins "mov" "q" [reg "rsp";reg "rbp"];
   reserve layout;
   ins "cmp" "q" [reg "rsp";mem 0 "rdi"];
   ins0 "jae" [plt "filc_stack_overflow_failure"];
   spill_root (thread_at layout) "rdi";
   ins "mov" "q" [reg "rdx";reg "r10"];
   spill_root (lower_at layout) "rcx";
   Label (LSym (block_name layout))].

Definition decoded_entry layout :=
  decode_line (reserve layout) = Some (IBinary BSub S64 (SImm (allocation layout)) RSP) /\
  decode_line (spill_root (thread_at layout) "rdi") =
    Some (IStore S64 RDI (mkAddress RBP (thread_at layout))) /\
  decode_line (spill_root (lower_at layout) "rcx") =
    Some (IStore S64 RCX (mkAddress RBP (lower_at layout))).

Definition after_entry code start l :=
  match branch_target l with
  | None => true
  | Some name =>
      match label_pc code name with
      | None => true
      | Some pc => Nat.ltb (start+9) pc
      end
  end.

Definition entry_at code entry start layout :=
  label_pc code entry = Some start /\
  firstn 9 (skipn start code) = entry_lines layout /\
  decoded_entry layout /\
  forallb (after_entry code start) code = true.

Definition entry_bp s := wrap S64 (get_reg S64 RSP s - 8).

Definition misses_word p a := a < p \/ p + 8 <= a.

Definition outside_entry layout s a :=
  misses_word (entry_bp s) a /\
  misses_word (wrap S64 (entry_bp s + thread_at layout)) a /\
  misses_word (wrap S64 (entry_bp s + lower_at layout)) a.

Definition entry_state layout s i t :=
  mapped t = mapped s /\
  get_reg S64 RCX t = get_reg S64 RCX s /\
  (if Nat.leb i 6 then get_reg S64 RDX t else get_reg S64 R10 t) = get_reg S64 RDX s /\
  ((8 <= i)%nat -> read_at S64 (bytes t) (effective_address (mkAddress RBP (lower_at layout)) t) =
       get_reg S64 RCX s) /\
  ((i <= 1)%nat -> get_reg S64 RSP t =
    if Nat.eqb i 1 then entry_bp s else get_reg S64 RSP s) /\
  ((2 <= i)%nat -> get_reg S64 RBP t = entry_bp s) /\
  forall a, outside_entry layout s a -> bytes t a = bytes s a.

Local Lemma advance_entry rt h layout s i u v l :
  decoded_entry layout ->
  nth_error (entry_lines layout) i = Some l ->
  entry_state layout s i u ->
  procedure_step rt h l u = Some (Continue None,v) ->
  entry_state layout s (S i) v.
Proof.
  intros (Sub & Thread & Lower) Line (Map & Base & Addr & Saved & Sp & Bp & Bytes) Step.
  do 9 (try (destruct i as [|i]; [injection Line as <- |])).
  all: try solve [destruct i; discriminate Line].
  all: cbn [Nat.leb] in Addr.
  all: cbn [procedure_step ins ins0 plt mem reg reserve spill_root] in Step.
  all: try injection Step as <-.
  all: try (unfold flow_step, check_step in Step;
    first [rewrite Sub in Step|rewrite Thread in Step|rewrite Lower in Step];
    cbn [step] in Step;
    first [injection Step as <- |destruct (accessible S64 _ u);
      [injection Step as <- |discriminate Step]]).
  all: try solve [repeat split;
    [exact Map|exact Base|exact Addr|lia|lia|intros _; exact (Bp ltac:(lia))|exact Bytes]].

  - destruct (accessible S64 _ u); [|discriminate]. injection Step as <-.
    specialize (Sp ltac:(lia)). cbn [Nat.eqb] in Sp. rewrite Sp.
    repeat split; [exact Map|exact Base|exact Addr|lia| |lia|].
    + intros _. rewrite get_set_reg_same by reflexivity. apply wrap_wrap.
    + intros a Away. rewrite <- (Bytes a Away).
      apply write_bytes_outside. exact (proj1 Away).
  - repeat split; [exact Map|exact Base|exact Addr|lia|lia| |exact Bytes].
    intros _. rewrite get_set_reg_same by reflexivity.
    rewrite wrap_small by apply get_reg_range. exact (Sp ltac:(lia)).
  - destruct (sized_register _ _); [|discriminate].
    destruct (memory_operand _); [|discriminate].
    destruct (accessible S64 _ u); [|discriminate]. injection Step as <-.
    repeat split; [exact Map|exact Base|exact Addr|lia|lia|intros _; exact (Bp ltac:(lia))|exact Bytes].
  - rewrite String.eqb_refl in Step.
    destruct (condition_holds _ _); [discriminate|]. injection Step as <-.
    repeat split; [exact Map|exact Base|exact Addr|lia|lia|intros _; exact (Bp ltac:(lia))|exact Bytes].
  - repeat split; [exact Map|exact Base|exact Addr|lia|lia|intros _; exact (Bp ltac:(lia))|].
    intros a Away. rewrite <- (Bytes a Away).
    apply write_bytes_outside. unfold effective_address.
    cbn [address_base address_displacement]. rewrite (Bp ltac:(lia)).
    exact (proj1 (proj2 Away)).
  - repeat split; [exact Map|exact Base| |lia|lia|intros _; exact (Bp ltac:(lia))|exact Bytes].
    cbn [Nat.leb]. rewrite get_set_reg_same by reflexivity.
    rewrite wrap_small by apply get_reg_range. exact Addr.
  - repeat split; [exact Map|exact Base|exact Addr| |lia|intros _; exact (Bp ltac:(lia))|].
    + intros _. set (a := effective_address (mkAddress RBP (lower_at layout)) u).
      change (read_at S64 (write_at S64 (bytes u) a (get_reg S64 RCX u)) a =
        get_reg S64 RCX s).
      rewrite read_write_at_same, wrap_small by apply get_reg_range. exact Base.
    + intros a Away. rewrite <- (Bytes a Away).
      apply write_bytes_outside. unfold effective_address.
      cbn [address_base address_displacement]. rewrite (Bp ltac:(lia)).
      exact (proj2 (proj2 Away)).
Qed.

(** ## All ways into the first block

    We inspect every branch target, including those after the
    prologue. A jump to its interior would let a later visit
    pick up a different value in the saved slot. *)

Local Lemma advance_in_code rt h code entry start layout s pc u v l :
  entry_at code entry start layout ->
  (start <= pc < start+9)%nat ->
  nth_error code pc = Some l ->
  entry_state layout s (pc-start) u ->
  procedure_step rt h l u = Some (Continue None,v) ->
  entry_state layout s (S pc-start) v.
Proof.
  intros (_ & Lines & Decode & _) Range At Before Next.
  replace (S pc-start)%nat with (S (pc-start)) by lia.
  apply (advance_entry rt h layout s _ u v l Decode); try assumption.
  rewrite <- Lines, nth_error_firstn, nth_error_skipn.
  rewrite (proj2 (Nat.ltb_lt (pc-start) 9) ltac:(lia)).
  replace (start+(pc-start))%nat with pc by lia. exact At.
Qed.

Lemma reached_entry rt hs code entry start layout s k pc t :
  entry_at code entry start layout ->
  arrives rt hs entry code s k pc t ->
  (pc <= start+9)%nat ->
  (start <= pc)%nat /\ entry_state layout s (pc-start) t.
Proof.
  intros Shape Seen. pose proof Shape as (Entry & _ & _ & Safe).
  induction Seen as [i At|n i u name Prior IH At
    |n i u op sz args dst v next Prior IH At Step Next]; intro Bound.
  - assert (i = start) by congruence. subst i.
    rewrite Nat.sub_diag. repeat split; try reflexivity; try lia.
  - destruct (IH ltac:(lia)) as [Lo Before]. split; [lia|].
    exact (advance_in_code rt (hs n i) code entry start layout s i u u _ Shape
      ltac:(lia) At Before eq_refl).
  - destruct dst as [target|].
    + pose proof (proj1 (forallb_forall _ _) Safe _ (nth_error_In _ _ At)) as Edge.
      unfold after_entry in Edge. rewrite (procedure_target _ _ _ _ _ _ Step) in Edge.
      change (label_pc code target = Some next) in Next.
      rewrite Next in Edge. apply Nat.ltb_lt in Edge. lia.
    + injection Next as <-.
      destruct (IH ltac:(lia)) as [Lo Before]. split; [lia|].
      exact (advance_in_code rt (hs n i) code entry start layout s i u v _ Shape ltac:(lia) At Before Step).
Qed.

Theorem entry_arguments rt hs code entry start layout s k t :
  entry_at code entry start layout ->
  arrives rt hs entry code s k (start+9) t ->
  mapped t = mapped s /\
  get_reg S64 R10 t = get_reg S64 RDX s /\
  read_at S64 (bytes t) (effective_address (mkAddress RBP (lower_at layout)) t) =
    get_reg S64 RCX s /\
  forall a, outside_entry layout s a -> bytes t a = bytes s a.
Proof.
  intros Shape Seen.
  destruct (reached_entry _ _ _ _ _ _ _ _ _ _ Shape Seen ltac:(lia))
    as [_ (Map & _ & Addr & Saved & _ & _ & Bytes)].
  replace (start + 9 - start)%nat with 9%nat in Addr by lia.
  exact (conj Map (conj Addr (conj (Saved ltac:(lia)) Bytes))).
Qed.

(** ## What the caller can conclude

    The disjointness condition depends on the two slots the
    allocator selected. If both slots and the saved base
    pointer miss the object header, we can state the access
    bounds in terms of the caller's original memory. *)

Definition separate_entry layout s :=
  forall d, -16 <= d < 0 ->
    outside_entry layout s (effective_address (mkAddress RCX d) s).

Definition argument_access_with (apart : machine -> Prop) s v off n r :=
  let p := get_reg S64 RDX s + off in
  mapped v = mapped s /\
  get_reg S64 RCX v = get_reg S64 RCX s /\
  get_reg S64 RAX v = p /\
  native_policy v None n r 1 /\
  (apart s ->
    header_preserved v s /\
    native_policy (set_reg S64 RAX p s) None n r 1 /\
    forall i, 0 <= i < n ->
      wrap S64 (p+i) = p+i /\
      get_reg S64 RCX s <= p+i < upper_word s).

Lemma argument_tests_with (apart : machine -> Prop) s v off n r :
  user_mapping s ->
  mapped v = mapped s ->
  get_reg S64 RCX v = get_reg S64 RCX s ->
  get_reg S64 RAX v = get_reg S64 RDX s + off ->
  native_policy v None n r 1 ->
  (apart s -> header_preserved v s) ->
  argument_access_with apart s v off n r.
Proof.
  intros User Map Base Addr Pass Keep. unfold argument_access_with.
  split; [exact Map|]. split; [exact Base|]. split; [exact Addr|].
  split; [exact Pass|]. intro Apart.
  specialize (Keep Apart). split; [exact Keep|].
  assert (Large : 16 <= get_reg S64 RCX v).
  { apply (user_header _ _ _ _ Pass). intros a Mapped. apply User. now rewrite <- Map. }
  split.
  - apply (reload_policy v _ _ _ _ _ Large); [exact Keep| |exact (eq_sym Base)|exact Pass].
    rewrite get_set_reg_same by reflexivity.
    rewrite <- Addr. apply wrap_small, get_reg_range.
  - intros i Index.
    pose proof (full_operand_bounds _ _ _ _ Pass i Index) as Bounds.
    pose proof (header_read _ _ S64 (-16) Large Keep ltac:(lia) ltac:(cbn; lia)) as Upper.
    cbn zeta in Bounds, Upper. rewrite <- Upper in Bounds.
    unfold upper_word, effective_address in *.
    cbn [address_base address_displacement] in Bounds.
    rewrite Base, Addr in Bounds. exact Bounds.
Qed.
