(** The callee retires its own locals before it delivers the result.
    Cleanup must leave older objects intact and preserve the sources
    of the pointers in the result. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Cfg Identity ExternalCalls ExternalMachine Steps Dominance Sites Walk Invariant Evidence Single.
From Backend Require Import LocatedAllocation LocatedSharedCaps LocatedLive LocatedCuts OpenIR LinkedIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested LocalPush LocalPath. Require Backend.LinkedExact.
From Backend Require LinkedRows InitialStep SelectLocalFrame SelectRetained Marked BufferedOrigin SelectTyped.
Import ListNotations.
From Backend Require Import LocalEnd.
Local Open Scope Z_scope.
(** Result conversion must preserve the sources of every delivered pointer. *)
Lemma delivered_by mark m f r cv raw o : compatible_return f (mkPending r cv) -> LocatedBindings.ordinary r ->
  return_form f raw -> Marked.good_out mark m raw -> delivery r cv raw = Some o ->
  Marked.good_out mark m o /\ exists ys, o = words_outcome ys /\ (r = CVoid \/ Forall2 accepts (result_words r) ys).
Proof.
  intros C O [(xs & -> & Form)|(xs & D & X & Form)] Good Out.
  - cbn [delivery deliver] in Out. destruct (_ <? _)%nat; [discriminate|]. destruct (map2_option _ _ _) as [ys|] eqn:Y; [|discriminate].
    injection Out as <-. split.
    + apply Marked.packed. eapply Marked.clean_map; [|apply Marked.clean_first; exact Good|exact Y].
      intros k x y A B. exact (Marked.clean_generic _ _ P k x y A B).
    + exists ys. split; [reflexivity|right; apply accept_list; eapply data_convert; eassumption].
  - destruct cv as [[cw kw]|].
    + assert (Eq : converted_outcome cw kw raw = Some o) by (destruct raw; try discriminate; exact Out).
      split; [exact (Marked.converted _ _ _ _ _ _ Good Eq)|exact (converted_accepts _ _ _ _ _ C O D X Form Eq)].
    + pose proof (converted_accepts _ _ _ _ raw C O D X Form eq_refl) as A.
      assert (Eq : Some (observed r raw) = Some o) by (destruct raw; try discriminate; exact Out).
      injection Eq as <-. destruct r as [|d k|ds]; try exact (conj Good A). destruct k; try exact (conj Good A).
      destruct raw; try exact (conj Good A). destruct x; try exact (conj Good A).
      split; [exact I|]. eexists [_]. split; [reflexivity|right]. constructor; [apply accept_form; cbn [form]; apply Z.mod_pos_bound; lia|constructor].
Qed.
Definition delivered := delivered_by LocalNested.clear.

(** Removing regions preserves the older rows when their entries and bytes stay fixed. *)
Lemma shrink m u t : intact m u -> region_step u t -> m_bytes t = m_bytes u -> m_aux t = m_aux u ->
  (forall b r, object_region b (m_regions m) = Some r -> r_kind r = Stack -> object_region b (m_regions t) = Some r) -> intact m t.
Proof.
  intros Old Keep Bytes Aux Stack b n H At Own. pose proof (Stack _ _ At eq_refl) as End. split; [exact End|].
  intros i I. destruct (proj2 (Old _ _ H At Own) i I) as [[_ Ex] Both]. rewrite Bytes,Aux. split; [|exact Both]. split.
  - exists b,(mkRegion b (Values.addr b+n) Memory.Stack Live). split; [exact End|cbn; lia].
  - intros d r F Range. destruct (Keep _ _ F) as (s & Was & [->|[_ ->]]); [exact (Ex _ _ Was Range)|cbn in Range; lia].
Qed.
(** The allocation history distinguishes the retiring frame's objects from older ones. *)
Lemma cleanup m u t ls fs : LinkedRows.book m u (ls::fs) -> intact m u -> invalidate_locals ls u = Some t -> intact m t.
Proof.
  intros Book Rows Pop. pose proof (LinkedRows.leave_book _ _ _ _ _ Book Pop) as New.
  intros b n H At Own. assert (K0 : r_kind (mkRegion b (Values.addr b+n) Stack Live) <> Heap) by discriminate. destruct (LinkedRows.untouched _ _ _ Book b _ At (or_introl K0)) as [_ N].
  destruct (SelectLocalFrame.return_other ls b u t ltac:(intro I; apply N; exists ls; split; [now left|exact I]) Pop) as (_ & B & A).
  eapply (shrink m u t Rows (proj1 (invalidate_locals_kept _ _ _ Pop)) B A); [|exact H|exact At|exact Own].
  intros d r F K. assert (X : r_kind r <> Heap) by congruence. exact (proj1 (LinkedRows.untouched _ _ _ New _ _ F (or_introl X))).
Qed.
Section Image.
Context {count:nat} (files:Fin.t count -> file) (L:links).
(** We run the body, convert its result and retire its locals in the same execution. *)
Theorem body : core_case files -> targets files L -> body_case files L.
Proof.
  intros Core T E IH ge s xs m o t dst f Found _ _ (ys & cv & fr & fuel & ir & raw & Conv & Frame & _ & Run & Stack & Last & Pop & Out) Pre.
  destruct (T _ _ _ _ Found) as ([j ->] & V & M & Free & Env).
  pose proof (push files ge s m xs j f ys cv fr fuel V M Pre Conv Frame) as Start.
  destruct Pre as (_ & _ & G & Src & Forms & O).
  destruct (path files Core _ _ _ _ _ V Free Env IH G Run Start) as (Canon & Globals & Form & Safe & Book & Rows & _).
  assert (Root : fr_fn (c_frame ir) = f).
  { pose proof (LinkedExact.root_path _ _ _ _ Run) as R. unfold LinkedExact.root in R. rewrite Stack in R.
    unfold packet_frame in Frame. destruct (Nat.ltb _ _); [discriminate|]. destruct (fn_blocks f); [discriminate|]. injection Frame as <-. exact R. }
  assert (N : normal raw) by (destruct raw; try discriminate; exact I).
  destruct (terminal _ _ _ V Canon Form Safe Stack N Last) as [F Good]. rewrite Root in F.
  destruct (LocalPush.converted _ _ _ _ _ _ _ Src Forms Conv) as (_ & _ & C).
  destruct (delivered _ _ _ _ _ _ C O F Good Out) as [Words Accept].
  unfold LinkedRows.frames in Book. rewrite Stack in Book. pose proof (LinkedRows.leave_book _ _ _ _ _ Book Pop) as End.
  pose proof (kept_ids_persists _ _ (invalidate_locals_kept _ _ _ Pop) (invalidate_locals_ids _ _ _ Pop)) as Later.
  split; [exact (invalidate_memory _ _ _ Canon Pop)|]. split; [exact End|]. split; [exact (retained files _ _ Later Globals)|].
  split; [|split; [exact (cleanup _ _ _ _ _ Book Rows Pop)|now right]].
  apply initial. split.
  - intros p P. apply unmarked. exact (InitialStep.transport _ _ _ _ (LinkedRows.kept_ids _ _ _ End) (proj1 Src p P)).
  - split.
    + intro a. rewrite (Marked.invalidated _ _ _ Pop). apply Marked.transport with (m:=c_mem ir); [exact Later|exact (proj1 (proj2 (proj1 (proj1 Safe))) a)].
    + assert (W : Forall (clean (c_mem ir)) (returned_words o)) by (destruct o; try contradiction; try exact Words; constructor; [exact Words|constructor]).
      intros p P. apply Forall_forall with (x:=WPtr p) in W; [|exact P]. exact (Marked.transport _ _ _ _ _ Later W).
Qed.
End Image.
