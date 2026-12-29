(** When a program stores a pointer, the collector may need to know
    which object it points to. The processor passes the object's
    [[lower]] and the current thread to the runtime. It passes zero
    for a constant because a constant names no object. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64StaticUsesLines Amd64LoopGuard
  Amd64AuditDecode Amd64EmitStack Amd64AuditRegisters Amd64AuditTransfer Amd64Checks
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectCopy SelectFile SelectFragment SelectMoves
  SelectStoreState SelectStoreSlow SelectRoutes.
From Backend Require SelectPollFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition lower_form rc s u v := match v with
  | Const _ => True
  | Tmp n => exists d, slot (rc_cx rc) (KLower (KTmp n)) = Some d /\ slot_ok rc s u d
  | Global _ => False end.

Section Steps.
Context {OutsideStep : OpenIR.effect}.
Context {rt os} (a : addresses rt (output_lines os)) (hs : nat -> nat -> havoc) (ge : genv)
  (md : Syntax.module) (rep : function_call -> lconfig -> nat -> machine -> Prop) (c : function_call) (l : lconfig).
Let code := output_lines os.
Let cut := cuts os md.
Context {functions : FileCall.table}.
Let run := segment FileCall.owned (FileCall.result functions) a hs ge (layout_of md) cut rep c.

Lemma move_next pc u t lines : moves a c (layout_of md) l u lines t ->
  amd64_reaches a c pc u -> placed_at code pc lines ->
  (amd64_reaches a c (S pc) t -> run (cut (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros (op & suf & args & -> & Permit & Step) Reach Here Done.
  destruct (placed_cons _ _ _ _ Here) as [Line _].
  eapply line_rule; [exact Line|exact Permit|]. intro h. rewrite Step.
  exists l. split; [apply rt_refl|]. apply Done. eapply reaches_step; [exact Reach|exact Line|exact (Step h pc)].
Qed.

Lemma label_next pc u name : amd64_reaches a c pc u -> nth_error code pc = Some (label name) ->
  (amd64_reaches a c (S pc) u -> run (cut (S pc)) l (S pc) u) -> run false l pc u.
Proof.
  intros (flags & tick & Path) Here Done. eapply skip_label; [exact Here|].
  apply Done. exists flags,tick. eapply at_label; eassumption.
Qed.

Lemma load_thread pc u s w base ro K arrays pl rc rest :
  let f := lf_fn (lc_frame l) in let t := set_reg S64 RDI (tls s) u in
  store_site a w md c f pl rc base (lc_mem l) -> pending_store a w md c s l base ro K arrays u ->
  amd64_reaches a c pc u -> placed_at code pc (slot_load (rc_cx rc) KThread "rdi" ++ rest) ->
  (amd64_reaches a c (S pc) t -> placed_at code (S pc) rest -> pending_store a w md c s l base ro K arrays t ->
    tls t = tls s -> run (cut (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros f t [_ _ _ _ _ Ready _ _ Plan Ctx Check _] Pending Reach Here Done.
  pose proof (pending_body _ _ _ _ _ _ _ _ _ _ _ _ _ Pending Plan Ctx) as Body.
  pose proof (running _ _ _ _ _ _ _ _ _ _ _ Pending) as State.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (SelectPollFrame.flags w md c _ rc s _ u (lc_mem l) Ready (mapped_stack _ _ _ _ _ _ _ _ _ _ _ Pending)
    Check Area Body High Limit Thread) as (off & Slot & Fit & _ & Safe & Access & Word & _).
  unfold slot_load,with_slot in Here. rewrite Slot in Here. cbn [app] in Here.
  destruct (placed_cons _ _ _ _ Here) as [Load Tail].
  eapply advance with (i:=Ordinary (ILoad S64 (mkAddress RBP (-off)) RDI));
    [exact Reach|exact Load|exact (f_equal (option_map Basic) (decode_stack_load off "rdi" RDI Fit eq_refl))|reflexivity| |].
  - intros p n r E. injection E as <- <- <-. exact Safe.
  - intro h. exists None,(S pc),t. split.
    { cbn [audit_step Amd64Step.step]. rewrite Access. unfold word_at in Word. unfold t. now rewrite Word,Thread. }
    split; [reflexivity|]. intro At. exists l. split; [apply rt_refl|]. apply Done; [exact At|exact Tail| |].
    + eapply scratch_store; [exact Ready|exact Pending|reflexivity|reflexivity|]. intros. now apply regs_set_reg_other.
    + unfold t,tls. rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range.
Qed.

Lemma load_lower pc u s w base ro K arrays pl rc v rest :
  let f := lf_fn (lc_frame l) in
  store_site a w md c f pl rc base (lc_mem l) -> pending_store a w md c s l base ro K arrays u -> lower_form rc s u v ->
  amd64_reaches a c pc u -> placed_at code pc (rlower_load rc v "rsi" ++ rest) ->
  (forall t, amd64_reaches a c (S pc) t -> placed_at code (S pc) rest -> pending_store a w md c s l base ro K arrays t ->
    bytes t = bytes u -> run (cut (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros f [_ _ _ _ _ Ready _ _ Plan Ctx _ _] Pending Form Reach Here Done.
  pose proof (pending_body _ _ _ _ _ _ _ _ _ _ _ _ _ Pending Plan Ctx) as Body.
  destruct (placed_split _ _ _ _ Here) as [Load Tail].
  assert (Move : exists x, moves a c (layout_of md) l u (rlower_load rc v "rsi") (set_reg S64 RSI x u)).
  { destruct v as [n|z|g]; cbn [lower_form] in Form.
    - destruct Form as (d & Slot & Ok). unfold rlower_load,lower_load,slot_load,with_slot. rewrite Slot.
      eexists. exact (reload a c (layout_of md) l s (bounds_at _ _ _ _ _ _ _ _ (running _ _ _ _ _ _ _ _ _ _ _ Pending))
        rc u d false "rsi" "esi" RSI Ok (proj1 (body_frame _ _ _ _ _ Body)) eq_refl eq_refl).
    - eexists. exact (immediate a c (layout_of md) l u "mov" "q" "rsi" false 0 RSI (or_introl eq_refl) eq_refl).
    - contradiction. }
  destruct Move as [x Move]. assert (Len : List.length (rlower_load rc v "rsi") = 1%nat).
  { destruct Move as (op & suf & args & -> & _). reflexivity. }
  rewrite Len,Nat.add_1_r in Tail. eapply move_next; [exact Move|exact Reach|exact Load|].
  intro At. eapply Done; [exact At|exact Tail| |reflexivity].
  eapply scratch_store; [exact Ready|exact Pending|reflexivity|reflexivity|]. intros. now apply regs_set_reg_other.
Qed.
End Steps.
