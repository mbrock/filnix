(** A buffered return reloads its destination from the frame. The
    body may change the result bytes, but it must keep them mapped
    and leave the saved destination alone. We follow these two
    obligations separately through spills and nested calls. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64File Amd64Xmm
  Amd64AuditDecode Amd64AuditWorld Amd64AuditInterface Amd64StaticUsesLines
  Amd64Frame Amd64EmitFrame Amd64Survives Amd64EmitPools Amd64AllocatedOffsets Amd64AllocatedLayout
  SelectTerms SelectRep ResultArea ResultExit.
From Backend Require SelectBuffer SelectFragment SelectRetained SetjmpExit SetjmpResult.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module B := SelectBuffer.

(** The entry proof records the low 64 bits of RBP. The frame
    addressing lemmas use the underlying integer. The move from RSP
    writes a full register and the remaining instructions leave it alone. *)
Section Prologue.
Context {rt : linkage} {code : list line} (a : addresses rt code).

Lemma save_regs saves u v : passes a (callee_save_stores saves) u v -> regs v = regs u.
Proof.
  revert u. induction saves as [|[r d] saves IH]; intros u R; [inversion R; reflexivity|].
  change (callee_save_stores ((r,d)::saves)) with
    ([ins "mov" "q" [reg (hreg64 r); mem (-d) "rbp"]] ++ callee_save_stores saves) in R.
  apply passes_app in R as (t & Store & Rest). rewrite (IH t Rest).
  destruct (hreg_named r) as [q Q]. apply (store_run a _ _ q _ RBP) in Store; [now subst t|exact Q|reflexivity].
Qed.

Lemma raw rc n e u : passes a (entry_start rc n) e u -> regs u RBP = get_reg S64 RBP u.
Proof.
  unfold entry_start. intros R. apply passes_app in R as (u3 & R & Rest).
  change (passes a ([ins "push" "q" [reg "rbp"]] ++ [ins "mov" "q" [reg "rsp"; reg "rbp"]] ++
    [ins "sub" "q" [imm (depth rc); reg "rsp"]]) e u3) in R.
  apply passes_app in R as (u1 & _ & R). apply passes_app in R as (u2 & Move & Sub).
  destruct (step_one a _ (Ordinary (IMov S64 (SReg RSP) RBP)) _ _ Move eq_refl eq_refl) as (h & dst & M).
  cbn [audit_step step source_value] in M. injection M as _ <-.
  destruct (passes_one _ _ _ _ Sub) as (h3 & pc & op & D & St). pose proof D as Dec.
  assert (op = Basic (Ordinary (IBinary BSub S64 (SImm (depth rc)) RSP))) as ->.
  { generalize dependent op. generalize (depth rc). intros d op D _. lazy -[fits_signed] in D;
    destruct (fits_signed S32 d); try discriminate; now injection D. }
  destruct (basic_step a _ _ _ _ _ _ _ Dec eq_refl St) as [dst3 S].
  cbn [audit_step step binary_writes binary_value source_value] in S. cbv zeta in S. injection S as _ <-.
  apply passes_app in Rest as (u5 & Shift & Rest).
  change (entry_regs_shift (Buffer n)) with
    ([ins "mov" "q" [reg "rdi"; reg "rax"]] ++ [ins "mov" "q" [reg "rsi"; reg "rdi"]]) in Shift.
  apply passes_app in Shift as (u4 & A & D5).
  destruct (step_one a _ (Ordinary (IMov S64 (SReg RDI) RAX)) _ _ A eq_refl eq_refl) as (h4 & d4 & M4).
  destruct (step_one a _ (Ordinary (IMov S64 (SReg RSI) RDI)) _ _ D5 eq_refl eq_refl) as (h5 & d5 & M5).
  cbn [audit_step step source_value] in M4,M5. injection M4 as _ <-. injection M5 as _ <-.
  apply passes_app in Rest as (u7 & Test & Rest).
  change ([ins "cmp" "q" [reg "rsp"; mem thread_stack_limit "rdi"]; ins0 "jae" [plt "filc_stack_overflow_failure"]])
    with ([ins "cmp" "q" [reg "rsp"; mem thread_stack_limit "rdi"]] ++
    [ins0 "jae" [plt "filc_stack_overflow_failure"]]) in Test.
  apply passes_app in Test as (u6 & C & J).
  destruct (step_one a _ (CompareStack RSP (mkAddress RDI thread_stack_limit)) _ _ C eq_refl eq_refl) as (h6 & d6 & M6).
  destruct (step_one a _ Overflow _ _ J eq_refl eq_refl) as (h7 & d7 & M7).
  cbn [audit_step CompareStack] in M6. cbv zeta in M6. destruct (accessible _ _ _); [|discriminate].
  cbn [audit_step] in M7. destruct (condition_holds _ _); [discriminate|]. injection M7 as _ <-. injection M6 as _ <-.
  apply passes_app in Rest as (u8 & Saves & Rest). apply passes_app in Rest as (u9 & T & F).
  unfold slot_store,with_slot in T,F.
  destruct (slot (rc_cx rc) KThread); [|destruct (passes_one _ _ _ _ T) as (? & ? & ? & Bad & _); discriminate].
  destruct (slot (rc_cx rc) KRetbuf); [|destruct (passes_one _ _ _ _ F) as (? & ? & ? & Bad & _); discriminate].
  apply (store_run a _ _ RDI _ RBP) in T; [|reflexivity|reflexivity].
  apply (store_run a _ _ RAX _ RBP) in F; [|reflexivity|reflexivity].
  subst u u9. change (regs u8 RBP = wrap S64 (regs u8 RBP)). rewrite (save_regs _ _ _ Saves).
  change (wrap S64 (get_reg S64 RSP u1) = wrap S64 (wrap S64 (get_reg S64 RSP u1))). now rewrite wrap_wrap.
Qed.
End Prologue.

(** ## The allocator keeps the destination separate *)

(** The allocator may share slots among temporaries, including the
    lower words of pointer arguments. Neither side of such an alias
    can name the saved destination. *)
Definition separate aliases := forall x y, In (x,y) aliases -> x <> KRetbuf /\ y <> KRetbuf.

Lemma unshared sy f pl : lower_function sy f = Some pl -> separate (fr_aliases (pl_frame pl)).
Proof.
  unfold lower_function. intro Low. destruct (fused_blocks _ _); [|discriminate].
  destruct (signature _ _); [|discriminate]. destruct (return_protocol _); [|discriminate].
  destruct (frame_of _ _ _ _) as [[[fr payload] locals]|] eqn:Frame; [|discriminate].
  destruct (all_some _ _); [|discriminate]. destruct (public_object _); [|discriminate]. injection Low as <-.
  unfold frame_of in Frame. destruct (temp_storage _ _ _ _) as [[[keys roots] aliases]|] eqn:Storage in Frame;
    [|discriminate]. injection Frame as <- <- <-. cbn [pl_frame fr_aliases].
  unfold temp_storage in Storage. destruct (setjmp_sites _).
  - destruct (temp_slots _ _ _) in Storage; [|discriminate]. injection Storage as <- <- <-.
    intros x y Hit. apply in_flat_map in Hit as [[d [pool i]] [_ Pair]].
    destruct pool; cbn [fst snd In] in Pair; intuition congruence.
  - destruct (orb _ _) in Storage; [discriminate|]. injection Storage as <- <- <-. intros x y [].
Qed.

Lemma shared fps aliases : separate aliases -> separate (share_aliases fps aliases).
Proof.
  intros Safe x y Hit. apply in_map_iff in Hit as [[src dst] [Update Member]].
  pose proof (Safe _ _ Member) as Original.
  destruct src; try (injection Update as <- <-; exact Original).
  destruct src; try (injection Update as <- <-; exact Original). cbn [fst] in Update.
  destruct (find _ _) as [[d q]|] in Update; [|injection Update as <- <-; exact Original].
  destruct (alias_of _ _) as [k|] eqn:Target in Update; [|injection Update as <- <-; exact Original].
  destruct (Nat.eqb _ _) in Update; [|injection Update as <- <-; exact Original].
  injection Update as <- <-. split; [discriminate|].
  unfold alias_of in Target. destruct (find _ _) as [[a b]|] eqn:Search in Target; [|discriminate].
  injection Target as <-. apply find_some in Search as [At _]. exact (proj2 (Safe a b At)).
Qed.

Theorem isolated md f sy pl rc : Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  slots_laid_out (rc_cx rc) /\ forall k off, slot (rc_cx rc) k = Some off ->
    k <> KRetbuf -> slot (rc_cx rc) KRetbuf <> Some off.
Proof.
  intros V M L. pose proof (entry_locals _ _ _ _ V M L) as Sized.
  assert (Safe : separate (fr_aliases (pl_frame (entry_plan f pl)))).
  { unfold entry_plan,share_param_lowers. destruct (shared_flights f); [|apply shared]; exact (unshared _ _ _ L). }
  unfold allocated_context. destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection 1 as <-.
  split; [exact (proj1 (allocated_frame_layout _ _ _ _ Sized))|].
  intros k off Slot Ne Ret. cbn [rc_cx] in Slot,Ret.
  destruct (allocated_offset_source _ _ _ _ _ _ _ Sized Slot Ret) as (src & A & [Eq|Alias]).
  - subst src. destruct A as [E|H]; [contradiction|exact (proj2 (Safe _ _ H) eq_refl)].
  - exact (proj1 (Safe _ _ Alias) eq_refl).
Qed.

(** ## Effects of the body *)

(** A segment ends in the same frame in which it began. It may
    include a complete nested call. Only the saved pointer needs
    byte equality. The rest of the frame and the caller's loan need
    mapping equality, even if the helper changes the heap map. *)
Section Body.
Context (rc : rctx) (c : function_call) (n : Z).
Let s := B.entry c.
Definition covered x := at_slot s (depth rc) <= x < stack s - 8 \/ B.area c n x.

Record effect (u v : machine) : Prop := {
  bp : regs v RBP = regs u RBP;
  maps : forall x, covered x -> mapped v x = mapped u x;
  cell : forall d, slot (rc_cx rc) KRetbuf = Some d ->
    forall i, 0 <= i < 8 -> bytes v (at_slot s d+i) = bytes u (at_slot s d+i)
}.

Lemma sequence u v : clos_refl_trans _ effect u v -> effect u v.
Proof.
  induction 1 as [u v H|u|u t v _ A _ D]; [exact H|constructor; reflexivity|].
  constructor.
  - now rewrite (bp _ _ D),(bp _ _ A).
  - intros x X. now rewrite (maps _ _ D x X),(maps _ _ A x X).
  - intros d S i I. now rewrite (cell _ _ D d S i I),(cell _ _ A d S i I).
Qed.

Lemma unchanged u v : regs v RBP = regs u RBP -> mapped v = mapped u -> bytes v = bytes u -> effect u v.
Proof. intros R M W. constructor; congruence. Qed.

(** A spill can reuse another temporary's home. Its offset must
    differ from the return slot, even when the spill is dead. *)
Lemma spill u k off z value : slots_laid_out (rc_cx rc) -> slot (rc_cx rc) k = Some off ->
  slot (rc_cx rc) KRetbuf <> Some off ->
  effect u (set_bytes (write_at z (bytes u) (at_slot s off) value) u).
Proof.
  intros Layout Slot Free. constructor; [reflexivity|reflexivity|]. intros d D i I.
  pose proof (slots_apart _ _ _ _ _ Layout Slot D ltac:(congruence)) as Apart.
  cbn [set_bytes bytes]. apply write_bytes_outside. unfold at_slot. destruct z; cbn; lia.
Qed.

(** The actual store instruction uses a displacement from RBP. The
    allocator proof rules out a collision without a new checker test. *)
Lemma store {rt code} (a : addresses rt code) md sy pl k off r q u v :
  Validate.valid md = Some true -> In (IFunc (call_function c)) md ->
  lower_function sy (call_function c) = Some pl -> allocated_context sy (call_function c) pl = Some rc ->
  slot (rc_cx rc) k = Some off -> k <> KRetbuf -> register r = Some (S64,q) ->
  get_reg S64 RBP u = stack s - 8 -> depth rc + 8 <= stack s ->
  passes a (slot_store (rc_cx rc) r k) u v -> effect u v.
Proof.
  intros V M L C Slot Ne Reg Base Room Run. destruct (isolated _ _ _ _ _ V M L C) as [Layout Distinct].
  destruct (Layout _ _ Slot) as [Range _]. unfold depth in Room.
  unfold slot_store,with_slot in Run. rewrite Slot in Run.
  rewrite (frame_store a off r q (stack s) u v Reg Base ltac:(lia) ltac:(lia) Run).
  exact (spill u k off S64 (get_reg S64 q u) Layout Slot (Distinct _ _ Slot Ne)).
Qed.

(** A suspended caller already protects every slot through [intact].
    The nested call need not preserve the contents of the loan. *)
Lemma nested u v : intact rc s u v -> regs v RBP = regs u RBP ->
  (forall x, covered x -> mapped v x = mapped u x) -> effect u v.
Proof.
  intros Words R M. constructor; [exact R|exact M|]. intros d D.
  apply Words. left. exists KRetbuf,d. now split.
Qed.

(** For an internal call the whole loan may already lie on the
    outer caller's stack. In that case the ordinary backing rule
    covers both regions, even if a nested helper maps fresh pages. *)
Lemma internal outer lend u v : SelectFragment.within outer s -> 0 <= depth rc -> limit s < at_slot s (depth rc) ->
  B.loan lend c n -> B.base c + 8 + 8*n <= stack (call_machine outer) -> backed outer u -> backed outer v ->
  intact rc s u v -> regs v RBP = regs u RBP -> effect u v.
Proof.
  intros [Top Same] Size Limit Loan Ceiling U V Words R. apply nested; [exact Words|exact R|].
  intros x X. assert (L : lent outer x).
  { apply SelectRetained.lent_stack. unfold stack_slack. destruct X as [X|X]; [lia|].
    pose proof (B.placement _ _ _ Loan) as Place. pose proof (proj1 (packet_range n (B.incoming_words c))).
    unfold B.area,SetjmpResult.space in X. unfold at_slot in Limit. fold s in Place. lia. }
  now rewrite (U x L),(V x L).
Qed.

Definition ready v := SetjmpExit.returns_at rc s v (B.base c) /\
  (forall x, B.area c n x -> mapped v x = true) /\
  regs v RBP = stack s - 8 /\ frame_placed (rc_cx rc) v.

Theorem preserved lend m ro auth u v : B.loan lend c n ->
  limit s < at_slot s (depth rc) -> backing (limit s - stack_slack) (World s m ro auth) ->
  area_kept rc (call_machine c) u -> regs u RBP = get_reg S64 RBP u ->
  clos_refl_trans _ effect u v -> ready v.
Proof.
  intros Loan Limit [Low [_ Map]] Kept Raw Steps. pose proof (sequence _ _ Steps) as E.
  assert (Stack : stack s = stack (call_machine c)) by exact (proj1 (taken_facts (call_machine c))).
  assert (Base : regs v RBP = stack s - 8) by now rewrite (bp _ _ E),Raw,(kept_base _ _ _ Kept),Stack.
  assert (Mapped : forall x, covered x -> mapped v x = mapped s x).
  { intros x X. rewrite (maps _ _ E x X),(kept_map _ _ _ Kept). reflexivity. }
  split.
  - apply (B.saved _ _ _ _ Kept). intros d D. apply read_at_agree. exact (cell _ _ E d D).
  - split.
    + intros x X. rewrite Mapped by now right. apply (B.readable _ _ _ Loan x).
      pose proof (B.placement _ _ _ Loan) as Place. pose proof (proj1 (packet_range n (B.incoming_words c))).
      unfold B.area,SetjmpResult.space in X. unfold s in *. lia.
    + split; [exact Base|]. unfold frame_placed. rewrite Base.
      change (cx_size (rc_cx rc)) with (depth rc). unfold stack_slack,at_slot in *.
      pose proof (get_reg_range S64 RSP s) as Range. change (0 <= stack s < size_modulus S64) in Range.
      split; [lia|]. intros x X. rewrite Mapped by now left. apply Map. left.
      change (limit s - 32768 <= x < stack s + 8). lia.
Qed.
End Body.

(** The caller supplies stack backing as well as the loan. We use
    the allocated plan to identify the prologue that saves RDI, then
    compose the effects of the remaining entry lines and the body. *)
Theorem before_stores {rt code} (a : addresses rt code) T lend md c n K ro pl rc u v :
  B.admit T lend md c n K ro ->
  lower_function (module_symbols md) (call_function c) = Some pl ->
  allocated_context (module_symbols md) (call_function c) pl = Some rc ->
  passes a (entry_start rc n) (call_machine c) u ->
  clos_refl_trans _ (effect rc c n) u v -> B.loan lend c n /\ ready rc c n v.
Proof.
  intros (V & InFile & _ & Loan & _ & _ & _ & p & r & auth & Low & C & _ & _ & _ & Limit & Back & _) L Alloc Run Body.
  assert (p = pl) by congruence. subst p. assert (r = rc) by congruence. subst r.
  change (limit (B.entry c) < stack (B.entry c) - (depth rc + 8 + 16) + 16) in Limit.
  split; [exact Loan|]. refine (preserved rc c n lend _ _ _ u v Loan _ Back _ (raw a _ _ _ _ Run) Body).
  - unfold at_slot. lia.
  - refine (area_received a rc _ n _ _ (context_frame _ _ _ _ _ V InFile L Alloc) _ Run).
    pose proof (proj1 (taken_facts (call_machine c))) as Eq.
    pose proof (proj1 Back) as Bound. unfold B.entry,stack_slack in *. lia.
Qed.
