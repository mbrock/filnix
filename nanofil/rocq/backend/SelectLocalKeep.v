(** A helper promises to preserve whole stack words, but a load from
    a local can read a single byte. We recover the value of each byte
    from its word in the [[frame]]. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Memory Semantics.
From Backend Require Import Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectRep SelectFragment SelectReturn SelectMoves SelectAuxSlot
  SelectLocalState SelectLocalInit SelectDriver.
Import ListNotations.
Local Open Scope Z_scope.

Lemma same_byte b c a n i : read_bytes n b a = read_bytes n c a -> 0 <= i < Z.of_nat n ->
  b (a+i) mod 256 = c (a+i) mod 256.
Proof.
  revert a i. induction n as [|n IH]; intros a i Eq Range; [lia|].
  cbn [read_bytes] in Eq. pose proof (Z.mod_pos_bound (b a) 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound (c a) 256 ltac:(lia)).
  destruct (Z.eq_dec i 0) as [->|Ne]; [rewrite Z.add_0_r; lia|].
  replace (a+i) with (a+1+(i-1)) by lia. apply IH; lia.
Qed.

Lemma same_range s u v d n :
  (forall k, 0 <= k < n -> contents s v (d-8*k) = contents s u (d-8*k)) ->
  forall i, 0 <= i < 8*n -> bytes v (at_slot s d+i) mod 256 = bytes u (at_slot s d+i) mod 256.
Proof.
  intros Keep i Range. pose proof (Z.div_mod i 8 ltac:(lia)). pose proof (Z.mod_pos_bound i 8 ltac:(lia)).
  replace (at_slot s d+i) with (at_slot s (d-8*(i/8))+i mod 8) by (unfold at_slot; lia).
  exact (same_byte _ _ _ 8 (i mod 8) (Keep (i/8) ltac:(lia)) ltac:(lia)).
Qed.

Definition local_words rc pm s u v := forall d, slot_ok rc s u d ->
  (forall n k, In (n,k) (pm_temps pm) -> ~ occupies pm n k (HSlot d)) ->
  slot (rc_cx rc) KAux <> Some d -> contents s v d = contents s u d.

Lemma kept_local space f pl rc s u v m x size base :
  layout_ok f pl rc x size = true -> exit_area rc s u -> local_words rc (allocated_placement f pl rc) s u v ->
  installed space rc s u m x size base -> installed space rc s v m x size base.
Proof.
  intros Test Area Keep (Lo & Hi & Align & Reg & Bytes & obj & root & Obj & Size & Root & Ptr & Count & Aux & Data).
  unfold layout_ok,storage in Test. rewrite Obj,Root in Test.
  rewrite !andb_true_iff in Test. destruct Test as [[[[[[[[[_ Bound] Pad] _] _] _] D] R] Words] _].
  apply Z.leb_le in Bound. apply Z.eqb_eq in Pad.
  assert (Width : ls_padded obj = 8*(ls_padded obj / 8)) by (pose proof (Z.div_mod (ls_padded obj) 8 ltac:(lia)); lia).
  assert (Same : forall d, local_slot rc (allocated_placement f pl rc) d = true -> contents s v d = contents s u d).
  { intros d Good. destruct (local_slot_ok _ _ _ _ _ Good Area) as [Slot [Free Scratch]]. exact (Keep d Slot Free Scratch). }
  assert (Both : forall i, 0 <= i < ls_padded obj / 8 ->
    contents s v (ls_payload obj-8*i) = contents s u (ls_payload obj-8*i) /\
    contents s v (ls_aux obj-8-8*i) = contents s u (ls_aux obj-8-8*i)).
  { intros i Range. apply forallb_forall with (x:=Z.to_nat i) in Words; [|apply in_seq; lia].
    rewrite Z2Nat.id in Words by lia. apply andb_true_iff in Words as [P A]. split; now apply Same. }
  split; [exact Lo|]. split; [exact Hi|]. split; [exact Align|]. split; [exact Reg|]. split; [exact Bytes|].
  exists obj,root. rewrite (Same _ R),(Same _ D). split; [exact Obj|]. split; [exact Size|]. split; [exact Root|].
  split; [exact Ptr|]. split; [exact Count|]. split; intros i Range.
  - replace (at_slot s (ls_aux obj)+8) with (at_slot s (ls_aux obj-8)) by (unfold at_slot; lia).
    rewrite (same_range s u v _ (ls_padded obj/8) (fun k H => proj2 (Both k H)) i ltac:(lia)).
    replace (at_slot s (ls_aux obj-8)) with (at_slot s (ls_aux obj)+8) by (unfold at_slot; lia). now apply Aux.
  - rewrite (same_range s u v _ (ls_padded obj/8) (fun k H => proj1 (Both k H)) i ltac:(lia)). now apply Data.
Qed.

Lemma kept_binding space f pl rc s u v m x n :
  layout_ok f pl rc x n = true -> exit_area rc s u -> local_words rc (allocated_placement f pl rc) s u v ->
  (uninstalled rc s u x -> uninstalled rc s v x) /\
  forall base, installed space rc s u m x n base -> installed space rc s v m x n base.
Proof.
  intros Test Area Words. split; [|intros; eapply kept_local; eassumption].
  intros Zero F obj root X. specialize (Zero F obj root X).
  unfold layout_ok in Test. rewrite X in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[[_ R] _] _]. destruct (local_slot_ok _ _ _ _ _ R Area) as [Slot [Free Scratch]].
  now rewrite (Words root Slot Free Scratch).
Qed.

Lemma private_live w md c s l u next v : live w md c l u ->
  (lc_callers l = [] -> s = call_machine c) ->
  (forall pl rc, let f := lf_fn (lc_frame l) in lower_function (module_symbols md) f = Some pl ->
    allocated_context (module_symbols md) f pl = Some rc -> exit_area rc s u) ->
  (forall label, lf_at (lc_frame l) <> Enter label None) ->
  (forall label, lf_at (lc_frame next) <> Enter label None) ->
  lc_mem next = lc_mem l -> lc_callers next = lc_callers l -> lf_fn (lc_frame next) = lf_fn (lc_frame l) ->
  preserves_locals (layout_of md) s l u next v -> live w md c next v.
Proof.
  intros Old Top Area A B Mem CS Fn (Locals & Later & Words).
  destruct (local_objects (lf_fn (lc_frame l))) as [|o obs] eqn:E.
  { unfold live. rewrite Fn,E. contradiction. }
  specialize (Top (proj1 (Old ltac:(rewrite E; discriminate)))).
  eapply carry; [exact Old|exact Fn|exact CS|exact Locals|exact A|exact B|exact Later|now rewrite Mem|].
  intros pl rc f Plan Ctx x n Check. rewrite Mem,<- Top.
  unfold layout_of in Words. cbn [allocated_layout lo_place] in Words.
  unfold function_placement in Words. fold f in Words. rewrite Plan,Ctx in Words.
  eapply kept_binding; [exact Check|exact (Area pl rc Plan Ctx)|].
  intros d Safe Free _. exact (Words d (slot_align _ _ _ _ Safe) Free).
Qed.
