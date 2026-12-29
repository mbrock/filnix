(** The caller checks the function address, saves it on the stack,
    and then checks the signature. We show that saving the address
    cannot overwrite the signature that the caller is about to read. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Text Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64ProcedureLoop Amd64StaticUsesLines Amd64AuditCompiler Amd64LoopGuard Amd64File
  Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectALU SelectSpill
  SelectFootprint SelectFastGuard SelectFastSetup SelectFastWindow SelectAccessStep SelectDriver SelectInv SelectFlow
  SelectLiveness SelectAuxSlot SelectCall SelectInvoke.
From Backend Require SelectRuntime SelectRetained.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma fast_prefix {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs c s l next u pl rc d p n base sig entry
    pc b idx (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let lines := prefix rc b idx p sig in let last := (pc + List.length lines)%nat in
  let result := FileCall.result (SelectRuntime.function_lower w) in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge -> SelectRuntime.honest w rt ->
  SelectRuntime.ready w md c -> reached md ge c l -> active_frame w md os a c s l u ->
  backed c u -> SelectRetained.resident w md c l u -> local_path ge (layout_of md) [] l next ->
  lc_mem next = lc_mem l -> lc_callers next = lc_callers l -> lf_fn (lc_frame next) = f ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  only_ghosts (lf_store (lc_frame l)) (lf_store (lc_frame next)) ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body pm rc s (lf_store (lc_frame l)) u -> aux_slot rc pm d = true -> slot (rc_cx rc) KAux = Some d ->
  pair_input rc s u (Tmp p) base base -> function_header u base ->
  symbol_address rt (function_object_symbol (name_text n)) = Some (base-16) ->
  SelectRuntime.function_lower w n = Some base -> SelectRuntime.fast_object w n = Some (sig,entry) ->
  placed_at (output_lines os) pc lines -> (forall j, (pc < j <= last)%nat -> cuts os md j = false) ->
  (forall v, active_frame w md os a c s next v -> backed c v -> SelectRetained.resident w md c next v ->
    contents s v d = base -> segment FileCall.owned result a hs ge (layout_of md) (cuts os md) after c false next last v) ->
  segment FileCall.owned result a hs ge (layout_of md) (cuts os md) after c false l pc u.
Proof.
  intros f sy pm lines last result V Plain Reads Env Honest Ready Path State Back Roots Steps Mem CS Fn Locals First Last Ghost
    Plan Ctx Body Aux Slot Pair Header Link Lower Row Here Inside Exit.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (aux_slot_ok _ _ _ _ _ Aux Area) as [Safe _].
  destruct (SelectRuntime.linked_fast _ _ Honest _ _ _ Row) as (base' & generic & Pin & _ & _ & Read).
  rewrite Lower in Pin. injection Pin as <-.
  destruct (current_call w md os a c s f (lc_callers l) (SelectInv.continuation _ _ _ _ _ _ _ _ State)) as (parent & Eq & Borrow).
  set (post := fun dst l' v => dst = (@None target) /\ l' = next /\ active_frame w md os a c s next v /\
    backed c v /\ SelectRetained.resident w md c next v /\ contents s v d = base).
  assert (Nonempty : lines <> []).
  { unfold lines,prefix,guard_lines. intros E. apply app_eq_nil in E as [_ E]. discriminate. }
  assert (Run : fragment result a parent ge (layout_of md) post lines pc l u).
  { pose proof (guard a parent (layout_of md) l rc u p n base d) as Guard. cbn zeta in Guard. rewrite <- Eq in Guard.
    specialize (Guard Area (proj1 (body_frame _ _ _ _ _ Body)) Pair Header Link Slot Safe).
    eapply trace_fragment with (post:=fun v => post None next v); [exact Nonempty| |].
    2: { intros v End. exists next. split; [exact (local_run _ _ _ _ _ Steps)|exact End]. }
    unfold lines,prefix. eapply trace_app; [exact Guard|]. intros t (v & Same & C & ->).
    destruct (saved_guard w md os a ge c s l next u v pl rc d base V Plain Reads Env Ready Path State Back Roots Steps
      Mem CS Fn Locals First Last Ghost Plan Ctx Body Aux Same (SelectRuntime.linked_origins _ _ Honest) Slot) as (At & Back' & Live & Word).
    set (t := set_bytes (write_at S64 (bytes v) (at_slot s d) base) v) in *.
    pose proof Live as (K & ro & arrays & Heap & _).
    destruct (Read _ _ (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap)) as (_ & _ & Map & Tag & _).
    pose proof (signature_equal a parent (layout_of md) l t n base sig (local_label (rc_cx rc) b (decimal idx) "generic")
      Link (proj1 Header) C Map Tag) as Check.
    rewrite <- (app_nil_r (compare_lines _ _)). eapply trace_app; [exact Check|]. intros z Preserve.
    split; [reflexivity|]. split; [reflexivity|]. pose proof Preserve as (Bytes & Mapped & Reg).
    split.
    - eapply keep_frame_local; [exact Ready|exact At| |reflexivity|exact Mapped|reflexivity|intros x _; now rewrite Bytes].
      destruct (here _ _ _ _ _ _ _ _ At) as (plan & ctx & P & A & H). exists plan,ctx. split; [exact P|].
      split; [exact A|exact (preserve_body _ _ _ _ _ _ Preserve H)].
    - split; [unfold backed; rewrite Mapped; exact Back'|]. split.
      + eapply register_roots; [exact Ready|exact Live|intros x E; now elim (Last x E)|exact Bytes|exact Mapped|].
        apply Reg; [now left|discriminate].
      + unfold contents in Word |- *. rewrite Bytes,Word. apply wrap_small. pose proof (proj1 Header). change (0 <= base < 2^64). lia. }
  assert (Outer : fragment result a c ge (layout_of md) post lines pc l u).
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|].
    destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _). rewrite Eq in Chain,Local.
    eapply nested_fragment; [exact Chain|exact Borrow|exact Local|exact Run]. }
  assert (Open : cuts os md last = false).
  { apply Inside. unfold last. destruct lines; [contradiction|cbn [List.length]; lia]. }
  destruct lines; [contradiction|].
  refine (placed_continuation FileCall.owned result a hs c ge (layout_of md) (cuts os md) after _ last l _ _ _ _ _
    (rt_refl _ _ _) Here eq_refl ltac:(intros; apply Inside; lia) Outer).
  intros dest l' t j _ (-> & -> & At & B & R & Word) To. change (j = last) in To. subst j. rewrite Open. now apply Exit.
Qed.
