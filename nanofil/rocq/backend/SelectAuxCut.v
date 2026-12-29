(** A helper may change the heap before the processor saves its
    result. We separate the change in the retained objects from the
    writes to the caller's [[frame]]. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep SelectDriver
  SelectRuntime SelectInv SelectMap SelectMapKeep SelectAuxPrivate SelectLocalKeep SelectFragment.
Import ListNotations.
Local Open Scope Z_scope.

Lemma grow w base u K m K' m' : mapped_slots w base K m u ->
  (forall x obj, K x -> object_region x (m_regions m) = Some obj ->
    K' x /\ exists next, object_region x (m_regions m') = Some next) -> mapped_slots w base K' m' u.
Proof.
  intros (Outer & Words & Rows & Cover) More. split; [exact Outer|]. split.
  - intros p o Path i I. eapply classified_more; [intros; now split|exact More|exact (Words _ _ Path i I)].
  - split; [|exact Cover]. intros p o Path. destruct (Rows _ _ Path) as [Count Cells].
    split; [exact Count|]. intros i I. destruct (Cells i I) as (Good & Away & Items).
    split; [exact Good|]. split; [exact Away|]. cbn zeta. intros NZ j J.
    eapply classified_more; [intros; now split|exact More|exact (Items NZ j J)].
Qed.

Lemma prior_headers w md os rt (a : Amd64File.addresses rt (output_lines os)) c l s u v pl rc :
  let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in
  active_frame w md os a c s l u -> SelectLocalState.live w md c l u ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> local_words rc (allocated_placement f pl rc) s u v ->
  headers f pl rc s v.
Proof.
  intros f sy State Alive Point Plan Ctx Words. eapply keep_headers; [|exact (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)|exact Words].
  eapply live_headers; [exact Alive| |exact Point|exact Plan|exact Ctx].
  intro Top. pose proof (continuation _ _ _ _ _ _ _ _ State) as Cont. now rewrite Top in Cont.
Qed.

Definition result_words md f pl rc s u v := local_objects f = [] \/
  headers f pl rc s u /\ untouched_words (lo_place (layout_of md) f) s u v.
