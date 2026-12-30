(** The collector needs to find pointers stored in a local variable.
    A slot in the [[frame]] points to their array once the function
    allocates the variable. Until then the slot holds zero. We show
    that temporary values and heap stores cannot overwrite the slot. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Abi Layout Regs Amd64Machine Amd64Word Amd64Memory Amd64Step
  Amd64StaticUsesLines Amd64Survives Located LocatedAllocation Gimso SelectRep SelectRuntime
  SelectMap SelectMapKeep SelectMapOrigin SelectAuxIndex SelectAuxRow SelectLocalState
  SelectLocalInit SelectLocalKeep SelectReturn SelectMoves SelectDriver.
Import ListNotations.
Local Open Scope Z_scope.

Definition headers f pl rc s u := rc_framed rc = true -> forall x n, In (x,n) (local_objects f) ->
  layout_ok f pl rc x n = true /\ exists obj root, storage rc x = Some (obj,root) /\
  (contents s u root = 0 \/ contents s u root = at_slot s (ls_aux obj) /\ contents s u (ls_aux obj) = ls_padded obj/8).

Lemma headers_at w md c l s u pl rc : let f := lf_fn (lc_frame l) in
  SelectLocalState.live w md c l u -> get_reg S64 RBP u = stack s - 8 ->
  (forall b, lf_at (lc_frame l) <> Enter b None) ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  headers f pl rc s u.
Proof.
  intros f Live Top Body Plan Ctx F x n Member.
  destruct (Live ltac:(intro E; unfold f in Member; now rewrite E in Member)) as (Outer & _ & State).
  rewrite Top in State. unfold f in *. destruct (lf_at (lc_frame l)) as [|b [p|]|]; try now elim (Body b).
  all: destruct State as (_ & _ & _ & _ & _ & _ & All); destruct (All pl rc Plan Ctx x n Member) as [Test Data];
    split; [exact Test|]; destruct (existsb _ _) in Data.
  all: try solve [unfold layout_ok in Test; destruct (storage _ _) as [[obj d]|] eqn:E; [|discriminate];
    exists obj,d; split; [reflexivity|left; exact (proj2 Data F obj d E)]].
  all: destruct Data as (base & _ & _ & _ & _ & _ & _ & obj & root & Obj & _ & Key & Ptr & Count & _);
    exists obj,root; split; [unfold storage; now rewrite Obj,Key|now right].
Qed.

Lemma live_headers w md c l s u pl rc : let f := lf_fn (lc_frame l) in
  SelectLocalState.live w md c l u -> SelectRep.active md s l u ->
  (forall b, lf_at (lc_frame l) <> Enter b None) ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  headers f pl rc s u.
Proof. intros f Live Active. exact (headers_at _ _ _ _ _ _ _ _ Live (active_base _ _ _ _ Active)). Qed.

Lemma keep_headers f pl rc s u v : headers f pl rc s u -> exit_area rc s u ->
  local_words rc (allocated_placement f pl rc) s u v -> headers f pl rc s v.
Proof.
  intros Old Area Words F x n X. destruct (Old F x n X) as (Test & obj & root & Obj & Values).
  split; [exact Test|]. exists obj,root. split; [exact Obj|].
  assert (Same : forall d, local_slot rc (allocated_placement f pl rc) d = true -> contents s v d = contents s u d).
  { intros d Good. destruct (local_slot_ok _ _ _ _ _ Good Area) as [Slot [Free Scratch]]. exact (Words d Slot Free Scratch). }
  unfold layout_ok in Test. rewrite Obj in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[[[_ D] R] _] _]. now rewrite (Same _ R),(Same _ D).
Qed.

Definition preserves_arrays w base K m s f pl rc u v := rc_framed rc = true -> forall o,
  SelectMapOrigin.loaded w u o (entry_plan f pl) ->
  array_row w base K m u (frame_link rc s) o -> array_row w base K m v (frame_link rc s) o.

Lemma array_name w md f pl rc s u o i : let sy := module_symbols md in
  validated md -> In (IFunc f) md -> lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  headers f pl rc s u -> rc_framed rc = true -> SelectMapOrigin.loaded w u o (entry_plan f pl) ->
  aux_index u (word_at u o) i ->
  exists x n obj root, In (x,n) (local_objects f) /\ layout_ok f pl rc x n = true /\ storage rc x = Some (obj,root) /\
    frame_link rc s+16+8*i = at_slot s root /\
    (contents s u root = 0 \/ contents s u root = at_slot s (ls_aux obj) /\ contents s u (ls_aux obj) = ls_padded obj/8).
Proof.
  intros sy Valid Fn Plan Ctx Heads F (_ & _ & _ & _ & Total & Sites & Locals) (_ & _ & Range).
  rewrite Total,Sites,Locals in Range. destruct (index_name _ _ _ _ Plan Range) as (before & x & n & after & Decl & Eq).
  assert (Member : In (x,n) (local_objects f)) by (rewrite Decl; apply in_or_app; right; now left).
  destruct (Heads F _ _ Member) as (Test & obj & root & X & Value).
  exists x,n,obj,root. split; [exact Member|]. split; [exact Test|]. split; [exact X|]. split; [|exact Value].
  unfold storage in X. destruct (nm_find _ _) in X; [|discriminate]. destruct (slot _ _) eqn:S in X; [|discriminate].
  injection X as _ <-. rewrite (named_index _ _ _ _ _ _ _ _ _ Valid Fn Plan Ctx Decl S),Eq. unfold frame_link,at_slot. lia.
Qed.

Lemma private_arrays w md base K m s f pl rc u v : let sy := module_symbols md in
  validated md -> In (IFunc f) md -> lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  metadata_kept w u v -> mapped v = mapped u -> headers f pl rc s u -> exit_area rc s u ->
  local_words rc (allocated_placement f pl rc) s u v -> preserves_arrays w base K m s f pl rc u v.
Proof.
  intros sy Valid Fn Plan Ctx Meta Map Heads Area Words F o Loaded Old.
  pose proof Loaded as (_ & _ & List & _). eapply update_row; [exact Meta|exact List|exact Old|].
  intros i I Slot. eapply same_array; [exact Meta|exact (proj1 (proj2 (proj2 (counts_kept _ _ _ _ Meta List)) 16 ltac:(auto)))|exact Slot|].
  destruct (array_name _ _ _ _ _ _ _ _ _ Valid Fn Plan Ctx Heads F Loaded I) as (x & n & obj & root & Member & Test & X & Eq & Values).
  rewrite Eq. intros q Q. split; [|unfold accessible; now rewrite Map].
  assert (Same : forall d, local_slot rc (allocated_placement f pl rc) d = true -> contents s v d = contents s u d).
  { intros d Good. destruct (local_slot_ok _ _ _ _ _ Good Area) as [Safe [Free Scratch]]. exact (Words d Safe Free Scratch). }
  unfold layout_ok in Test. rewrite X in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[[[_ D] R] Cells] _]. destruct Q as [->|[NZ Q]]; [exact (Same _ R)|].
  change (contents s u root <> 0) in NZ. destruct Values as [Zero|[Ptr Count]]; [contradiction|].
  change (word_at u (at_slot s root) = at_slot s (ls_aux obj)) in Ptr. rewrite Ptr in Q.
  destruct Q as [->|(j & J & ->)]; [exact (Same _ D)|].
  change (word_at u (at_slot s (ls_aux obj)) = ls_padded obj/8) in Count. rewrite Count in J.
  apply forallb_forall with (x:=Z.to_nat j) in Cells; [|apply in_seq; lia]. rewrite Z2Nat.id in Cells by lia.
  replace (at_slot s (ls_aux obj)+8+8*j) with (at_slot s (ls_aux obj-8-8*j)) by (unfold at_slot; lia).
  exact (Same _ (proj2 (proj1 (andb_true_iff _ _) Cells))).
Qed.
