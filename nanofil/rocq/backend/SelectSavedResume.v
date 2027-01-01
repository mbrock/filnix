(** The caller reads the buffer before releasing it. One located
    return accounts for the whole sequence. We keep the exact final
    machine so that a separate proof can track the heap and roots. *)
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Syntax Values Memory Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Emit EmitObject Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64File Amd64AuditCompiler Amd64StaticUsesLines Amd64Survives Located LocatedAllocation
  SelectRep SelectFile SelectFragment SelectTerms SelectStack SelectCall SelectRelease
  SelectInv SelectMoves ResultArea SelectBuffer.
From Backend Require SelectBufferStep SelectBufferInputs SelectBufferStore SelectReleaseLocals SelectRetained.
From Backend Require SelectRuntime SelectBufferRet SelectSavedSuspend SelectSavedReturn
  SelectSavedStatus SelectSavedCopies SelectSavedLayout SelectSavedStep SelectSavedFrame SelectSavedDistinct.
Import ListNotations.
Local Open Scope Z_scope.
Module C := SelectSavedCopies.
Module L := SelectSavedLayout.
Module S := SelectSavedSuspend.

(** The caller reads each lower at its offset in the result buffer.
    Address and integer cells each advance the cursor by one word. *)
Fixpoint rooted w K m ro t p xs := match xs with
  | [] => True
  | x::rest => (match x with
      | CCap cap => SelectRuntime.home_lower w K m ro t (read_at S64 (bytes t) p) cap
      | _ => True end) /\ rooted w K m ro t (p+8) rest end.

Lemma received w K m ro t c lend xs : SelectBufferStep.provenance w K m ro t c lend (Rets xs) ->
  rooted w K m ro t (base c+8) (C.cells (Rets xs)).
Proof.
  intros (zs & Roots & Words). unfold SelectBufferInputs.roots in Roots. cbv zeta in Roots.
  repeat match type of Roots with match ?v with _ => _ end => destruct v; try contradiction end.
  all: cbn [SelectBufferStore.deposited] in Words;
    repeat match type of Words with _ /\ _ => destruct Words as [_ [<- Words]] end;
    cbn [C.cells flat_map app rooted]; tauto.
Qed.

(** A later spill cannot overlap a different aligned result slot. *)
Lemma untouched rc s t ks hs d : Forall2 (C.destination rc s t) ks hs ->
  d mod 8 = 0 -> ~ In (HSlot d) hs -> forall p y,
    contents s (C.replay s t p hs y) d = contents s y d.
Proof.
  intro D. induction D as [|k h ks hs Dest More IH]; intros Align Fresh p y; [reflexivity|].
  cbn [C.replay]. rewrite (IH Align (fun H => Fresh (or_intror H))).
  destruct h as [r|e|]; [reflexivity| |contradiction].
  cbn [C.write]. rewrite spill_other; [reflexivity|intro E; apply Fresh; left; congruence|exact Align|].
  exact (slot_align _ _ _ _ (proj2 Dest)).
Qed.

Lemma copied w K m ro rc s t ks hs : Forall2 (C.destination rc s t) ks hs -> NoDup hs ->
  forall xs p y d cap, rooted w K m ro t p xs -> In (HSlot d,CCap cap) (combine hs xs) ->
    SelectRuntime.home_lower w K m ro t (contents s (C.replay s t p hs y) d) cap.
Proof.
  intro D. induction D as [|k h ks hs Dest More IH]; intros ND [|x xs] p y d cap Roots Here; try contradiction.
  inversion ND as [|? ? Fresh Unique]; subst. destruct Roots as [Root Tail]. cbn [C.replay].
  destruct Here as [Eq|Here].
  - injection Eq as -> ->. rewrite (untouched _ _ _ _ _ _ More (slot_align _ _ _ _ (proj2 Dest)) Fresh).
    unfold contents. cbn [C.write bytes set_bytes set_reg]. rewrite read_write_at_same,wrap_small by apply read_at_range.
    exact Root.
  - exact (IH Unique xs (p+8) _ d cap Tail Here).
Qed.

Definition result_roots w K m ro s v hs xs := forall d cap,
  In (HSlot d,CCap cap) (combine hs (C.cells (Rets xs))) ->
  SelectRuntime.home_lower w K m ro v (contents s v d) cap.

Theorem ordinary {rt os} (a : addresses rt (output_lines os)) (result : FileCall.exit_contract)
    w md outer parent c l before lf pl rc n site u ge t T K ro m target xs
    b rs args eb idx payload reads tag ch child fuel m' r :
  let f := lf_fn (lc_frame l) in let g := call_function c in let res := CTuple rs in
  let s := call_machine parent in let sy := module_symbols md in let lo := allocated_layout sy in
  let hs := L.homes_for (function_placement sy (lf_fn lf)) res in let ws := fast_args args in
  let words := C.cells (Rets xs) in let st := C.install (refresh (lf_store lf) t) hs words in
  let start := mkLConfig child ((lf,mkPending res None)::lc_callers l) m fuel in
  let cfg := config_of lo start in let next := mkLConfig (with_store lf st) (lc_callers l) m' fuel in
  valid md = Some true -> In (IFunc f) md -> In (IFunc g) md ->
  In b (fn_blocks f) -> In (Call res (Global (fn_name g)) args) (b_insts b) ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PAbi (S.actions g tag n args ch))) (eb_insts eb) ->
  lower_inst sy payload reads (FPlain (Call res (Global (fn_name g)) args)) =
    Some (PAbi (S.actions g tag n args ch)) ->
  SelectRuntime.ready w md outer ->
  SelectSavedReturn.continuation w md os rt a outer parent c l before lf pl rc n ws site u ->
  callers_linked w (call_machine outer) (entry c) u -> SelectRuntime.word_at u (tls (entry c)) = limit (entry c) ->
  SelectBufferRet.delivered T K ro m c n u r (fun p => stack before - buffer_bytes n <= p < stack before) t (Rets xs) ->
  backed outer t -> reply T K ro m c n target t (Rets xs) ->
  SelectSavedReturn.restored md outer parent c l lf rc n ws t ->
  SelectBufferStep.provenance w K m ro t c (fun p => stack before - buffer_bytes n <= p < stack before) (Rets xs) ->
  SelectReleaseLocals.released_locals K m m' ->
  Semantics.step ge cfg = return_step cfg (Rets xs) -> invalidate_locals (lf_locals child) m = Some m' ->
  lstep ge lo start next /\ exists ks, ch = ChSlots ks /\ NoDup hs /\ Forall2 (C.destination rc s t) ks hs /\
    fragment result a outer ge lo
    (fun dst after v => dst = None /\ after = next /\ active_frame w md os a outer s next v /\
      backed outer v /\ mapped v = mapped t /\ result_roots w K m' ro s v hs xs /\ exists h k j,
      let y := SelectSavedStatus.checked k (released (packet n ws) h t) in
      v = released (buffer_bytes n) j (C.replay s t (base c+8) hs y))
    (SelectSavedStatus.suffix rc n ws ks) (S site) start t.
Proof.
  intros f g res s sy lo hs ws words st start cfg next V Member G Block CallIn EB Emitted Lower
    Ready Cont Links Limit Delivered Back Reply Restored Source Gone Return Free.
  pose proof Cont as (_ & Frame & _ & Fn & _ & Plan & Alloc & _). fold f sy in Fn,Plan,Alloc.
  assert (Distinct : NoDup hs).
  { unfold hs. rewrite Fn.
    exact (SelectSavedDistinct.distinct md f pl rc g b res args eb idx payload reads tag n ch
      V Member Plan Alloc G Block CallIn EB Emitted Lower). }
  assert (Step : lstep ge lo start next).
  { pose proof Reply as (_ & _ & _ & Payload & _).
    rewrite <- Fn in Member,Block. exact (SelectSavedStep.returned md ge child lf (lc_callers l) rs args b
      m m' fuel T K ro c n t xs V Member G Block CallIn Return Free Payload (SelectSavedStep.separate _ _ Distinct)). }
  split; [exact Step|].
  destruct (L.layout a w md outer s l before t pl rc V Member Plan Alloc Ready Frame Back
    g b res args eb idx payload reads tag n ch G Block CallIn EB Emitted Lower) as (ks & Eq & Dest & Len).
  assert (D : Forall2 (C.destination rc s t) ks hs /\ Z.of_nat (List.length hs) = n).
  { unfold hs,function_placement. rewrite Fn,Plan,Alloc. auto. }
  exists ks. split; [exact Eq|]. split; [exact Distinct|]. split; [exact (proj1 D)|].
  refine (C.ordinary a w md outer parent c l before lf pl rc n ws site u Ready Cont
    ge lo _ start t ks hs T K ro m target (Rets xs) Back Reply Restored (proj1 D) (proj2 D) _).
  intros h k j y v Map _ Body. exists next. split; [now apply rt_step|].
  split; [reflexivity|]. split; [reflexivity|]. split.
  - exact (SelectSavedFrame.transport a w md outer parent c l before lf pl rc n ws site u t
      Ready Cont Back Restored Links Limit T K ro m r (Rets xs) Delivered ks hs h k j st m' fuel (proj1 D) Map Body).
  - split; [intros p P; rewrite Map; now apply Back|]. split; [exact Map|]. split; [|now exists h,k,j].
    assert (Keep : private_change (call_machine outer) t v).
    { apply (outer_change _ _ _ _ (bounds_at _ _ _ _ _ _ _ _ Frame) Map).
      set (z := released (buffer_bytes n) j (released (packet n ws) h t)).
      assert (Bytes : bytes z = bytes t) by (unfold z; now rewrite !released_bytes).
      intros q Q. unfold v. rewrite released_bytes,<- Bytes.
      eapply SelectSavedFrame.local; [exact (proj1 D)| | |].
      - exact (body_frame _ _ _ _ _ (proj2 (proj2 (proj2 (Restored h j))))).
      - intros x _. unfold z. rewrite released_bytes. reflexivity.
      - unfold top_link. rewrite Bytes. exact Q. }
    intros d cap Here. pose proof (copied _ _ _ _ _ _ _ _ _ (proj1 D) Distinct _ _ y d cap
      (received _ _ _ _ _ _ _ _ Source) Here) as Root.
    unfold contents in Root |- *. unfold v at 2. rewrite released_bytes.
    eapply SelectRetained.home_change; [exact (SelectReleaseLocals.home Gone _ _ _ _ _ Root)|reflexivity|auto|auto|auto|].
    exact (SelectRetained.private_metadata _ _ _ _ _ Ready Keep).
Qed.
