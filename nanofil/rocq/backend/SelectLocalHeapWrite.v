(** Why does a local keep its value when the function writes through
    a heap pointer? We show that neither the pointer's destination
    nor its [[shadow]] overlaps the local in either machine. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Memory Runtime Semantics.
From Backend Require Import SelectFootprint Plan Abi Layout Regs Amd64Machine Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectRep SelectReturn SelectRetained SelectCopy SelectLocalState SelectLocalFrame SelectLocalSpace
  SelectLocalInit SelectLocalKeep SelectLocalPrefix.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

(** Every installed local has a live stack region. A heap operation
    may retain other kinds of regions without claiming a local. *)
Lemma exclude_stack w md c f pl rc st locals cs b ins j m fuel u (K : SelectFootprint.tracked) (more : SelectFootprint.tracked) :
  let l := at_inst f st locals cs b ins j m fuel in
  live w md c l u -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc -> excludes_locals (lc_frame l) K ->
  (forall h r, object_region h (m_regions m) = Some r -> r_life r = Live -> r_kind r = Stack -> more h -> K h) ->
  excludes_locals (lc_frame l) more.
Proof.
  intros l State Plan Ctx Old Prior x n base Member At New.
  assert (Nonempty : local_objects f <> []) by (intro E; change (In (x,n) (local_objects f)) in Member; now rewrite E in Member).
  destruct (State Nonempty) as (_ & _ & _ & _ & _ & _ & _ & _ & All).
  destruct (All pl rc Plan Ctx x n Member) as [_ Value].
  destruct (existsb _ _) in Value; [destruct Value; congruence|].
  destruct Value as (base' & Eq & _ & _ & _ & Reg & _).
  assert (base' = base) by congruence. subst base'.
  exact (Old x n base Member At (Prior _ _ Reg eq_refl eq_refl New)).
Qed.

(** A pointer read may retain a previously unneeded header for a
    freed object. Every installed local still has a live region. *)
Lemma exclude_live w md c f pl rc st locals cs b ins j m fuel u (K : SelectFootprint.tracked) (more : SelectFootprint.tracked) :
  let l := at_inst f st locals cs b ins j m fuel in
  live w md c l u -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc -> excludes_locals (lc_frame l) K ->
  (forall h r, object_region h (m_regions m) = Some r -> r_life r = Live -> more h -> K h) ->
  excludes_locals (lc_frame l) more.
Proof.
  intros l State Plan Ctx Old Prior. eapply exclude_stack; [exact State|exact Plan|exact Ctx|exact Old|].
  intros h r Found Life _. exact (Prior h r Found Life).
Qed.

Lemma heap_write w md c f pl rc st last locals cs b ins rest j m t fuel s u v K base obj :
  let l := at_inst f st locals cs b ins j m fuel in
  live w md c l u -> get_reg Amd64Word.S64 RBP u = stack s - 8 -> get_reg Amd64Word.S64 RBP v = stack s - 8 ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  exit_area rc s u -> local_words rc (allocated_placement f pl rc) s u v ->
  declarations ins = declarations rest -> excludes_locals (lc_frame l) K ->
  K base -> object_region base (m_regions m) = Some obj -> m_regions t = m_regions m ->
  (forall a, ~ Values.addr base <= a < r_end obj -> m_bytes t a = m_bytes m a /\ m_aux t a = m_aux m a) ->
  live w md c (at_inst f last locals cs b rest j t fuel) v.
Proof.
  intros l Old BP BP' Plan Ctx Area Words Decl Excluded Kept Found Regions Write Objects.
  unfold live in Old. rewrite BP in Old. rewrite BP'.
  destruct (Old Objects) as (Outer & Fn & Once & Unique & L & Span & H & Pending & All).
  split; [exact Outer|]. split; [exact Fn|].
  split; [exact Once|]. split; [exact Unique|].
  cbn [used_to l at_inst lc_frame lc_callers lf_fn lf_locals lf_at lc_mem remaining] in *. rewrite <- Decl.
  split; [exact L|]. split; [exact Span|]. split; [exact H|]. split.
  - intros More. destruct (Pending More) as (A & B & C & D & Room).
    split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact D|].
    intros a Range. rewrite Regions. exact (Room a Range).
  - intros p r P R x n Member. rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-.
    destruct (All pl rc Plan Ctx x n Member) as [Layout Init]. split; [exact Layout|].
    destruct (existsb _ _).
    { split; [exact (proj1 Init)|]. exact (proj1 (kept_binding (SelectRuntime.local_space w) _ _ _ _ _ _ m _ _ Layout Area Words) (proj2 Init)). }
    destruct Init as (d & Eq & Before). exists d. split; [exact Eq|].
    destruct (kept_local _ _ _ _ _ _ _ _ _ _ _ Layout Area Words Before)
      as (Low & High & Align & Region & Own & o & root & Obj & Size & Root & Ptr & Count & Data).
    split; [exact Low|]. split; [exact High|]. split; [exact Align|]. split; [now rewrite Regions|].
    split; [unfold exclusive,in_object; rewrite Regions; exact Own|].
    exists o,root. split; [exact Obj|]. split; [exact Size|]. split; [exact Root|]. split; [exact Ptr|].
    split; [exact Count|]. intros i Range.
    assert (Outside : ~ Values.addr base <= Values.addr d+i < r_end obj).
    { intro Inside. apply (Excluded x n d Member Eq). now rewrite <- (proj2 (Own i Range) base obj Found Inside). }
    rewrite (proj1 (Write (Values.addr d+i) Outside)). now apply Data.
Qed.
