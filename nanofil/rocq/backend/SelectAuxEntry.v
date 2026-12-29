(** A [[poll]] can run before the first local allocation. The
    prologue must therefore clear every auxiliary slot, even when
    the function has not touched any of its objects yet. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Abi Layout Regs Amd64Machine Amd64Word Amd64Memory Amd64Asm
  Amd64Survives Amd64StaticUsesLines Amd64Step Gimso SelectTerms SelectRep SelectRuntime
  SelectMap SelectMapOrigin SelectInstall SelectMapEntry SelectReturn SelectAuxLayout SelectAuxIndex
  SelectAuxRow SelectLocalState SelectLocalInit.
Local Open Scope Z_scope.

Lemma direct_count rc s v pl im src : exit_area rc s v -> check_entry_slots rc pl im src = true ->
  rc_framed rc = true -> Zlength (fr_roots (pl_frame pl)) < 2^32-1.
Proof.
  intros Area Test Linked. set (n := Zlength _) in *.
  destruct (Z_lt_ge_dec 0 n) as [Pos|Small]; [|lia].
  pose proof (entry_index _ _ _ _ (n-1) Test Linked ltac:(lia)) as Slot.
  apply andb_true_iff in Slot as [Bounds _]. unfold slot_test in Bounds.
  rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq in Bounds.
  pose proof (proj1 (exit_link _ _ _ Area Linked)).
  pose proof (exit_disp _ _ _ Area) as Fit. apply fits_signed_iff in Fit.
  change (-2147483648 <= depth rc < 2147483648) in Fit. lia.
Qed.

Lemma fresh_slot rt rc c im v pl src i : let n := Zlength (fr_roots (pl_frame pl)) - Zlength (pl_sites pl) in
  let d := cx_base (rc_cx rc)-16-8*i in
  agrees rt rc c im v -> check_entry_slots rc pl im src = true -> rc_framed rc = true ->
  0 <= i -> n-pl_nlocals pl <= i < n -> slot_test rc d = true /\ contents (call_machine c) v d = 0.
Proof.
  intros n d Image Test F Low Range.
  assert (Sites : 0 <= Zlength (pl_sites pl)) by (rewrite Zlength_correct; lia).
  pose proof (entry_index _ _ _ _ i Test F ltac:(unfold n in *; lia)) as Slot.
  apply andb_true_iff in Slot as [Bounds _]. split; [exact Bounds|].
  unfold check_entry_slots in Test. rewrite F in Test. apply andb_true_iff in Test as [Zero _].
  unfold empty_suffix in Zero. fold n in Zero.
  apply forallb_forall with (x:=Z.to_nat (n-1-i)) in Zero; [|apply in_seq; lia].
  rewrite Z2Nat.id in Zero by lia. replace (n-1-(n-1-i)) with i in Zero by lia.
  apply same_source_eq in Zero. unfold slot_test in Bounds. rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq in Bounds.
  unfold d. rewrite (slot_at _ _ _ _ _ Image (cx_base (rc_cx rc)-16-8*i) ltac:(lia) ltac:(tauto)),Zero. reflexivity.
Qed.

Lemma fresh_name rt md rc c im v f pl src x size : let sy := module_symbols md in
  validated md -> In (IFunc f) md -> lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  agrees rt rc c im v -> check_entry_slots rc pl im src = true -> In (x,size) (local_objects f) ->
  uninstalled rc (call_machine c) v x.
Proof.
  intros sy Valid Fn Plan Ctx Image Test Member F obj d X.
  apply in_split in Member as (before & after & Decl).
  unfold storage in X. destruct (nm_find _ _) in X; [|discriminate]. destruct (slot _ _) eqn:S in X; [|discriminate].
  injection X as _ <-. rewrite (named_index _ _ _ _ _ _ _ _ _ Valid Fn Plan Ctx Decl S).
  destruct (suffix_layout _ _ _ Plan) as (pre & post & Roots & Sites & Size & _).
  unfold first_aux,entry_plan,share_param_lowers in *. destruct (shared_flights f);
    cbn [pl_frame fr_roots pl_sites pl_nlocals] in *.
  all: eapply (fun low range => proj2 (fresh_slot _ _ _ _ _ _ _ _ Image Test F low range));
    rewrite Roots,<- Sites,<- Size,Decl,!Zlength_correct,!length_app,length_map,length_app; cbn [length]; lia.
Qed.

Lemma stack_array_word w md c v q : let s := call_machine c in ready w md c ->
  (tls s+24 <= limit s-stack_slack \/ stack s+8 <= tls s) ->
  limit s-stack_slack <= q -> q+8 <= stack s -> 0 <= q -> q mod 8 = 0 -> accessible S64 q v = true ->
  aux_readable v q /\ aux_apart (tls s) q /\ forall x, q <= x < q+8 -> reserved s x \/ outer_word s x.
Proof.
  intros s Ready Sep Low High Pos Align Read. pose proof (get_reg_range S64 RSP s) as Bound.
  change (0 <= stack s < 2^64) in Bound. split.
  { split; [exact Pos|]. split; [exact (Z.le_trans _ _ _ High (Z.lt_le_incl _ _ (proj2 Bound)))|now split]. }
  split; [split; [lia|]|intros; left; left; lia].
  intros x X Buffer. apply (proj2 (proj2 (initial_cc _ _ _ Ready) x Buffer)). fold s. lia.
Qed.

Lemma entry_arrays w md c K m f pl rc rt inner im src v o :
  let s := call_machine inner in let base := call_machine c in
  ready w md c -> (tls base+24 <= limit base-stack_slack \/ stack base+8 <= tls base) ->
  stack s <= stack base -> limit s = limit base -> stack s mod 16 = 8 ->
  exit_area rc s v -> agrees rt rc inner im v -> check_entry_slots rc pl im src = true ->
  rc_framed rc = true -> SelectMapOrigin.loaded w v o (entry_plan f pl) ->
  array_row w base K m v (frame_link rc s) o.
Proof.
  intros s base Ready Sep High Limit Align Area Image Test F (_ & _ & _ & _ & Total & Sites & Locals).
  unfold array_row,aux_index. rewrite Total,Sites,Locals. unfold entry_plan,share_param_lowers.
  destruct (shared_flights f); cbn [pl_frame fr_roots pl_sites pl_nlocals].
  all: split; [intros; exact (direct_count _ _ _ _ _ _ Area Test F)|]; intros i (_ & Size & Range);
    destruct (fresh_slot _ _ _ _ _ _ _ i Image Test F ltac:(lia) Range) as [Good Zero];
    set (d := cx_base (rc_cx rc)-16-8*i) in *;
    replace (frame_link rc s+16+8*i) with (at_slot s d) by (unfold frame_link,at_slot,d; lia);
    change (word_at v (at_slot s d) = 0) in Zero;
    unfold slot_test in Good; rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq in Good;
    pose proof (exit_low _ _ _ Area); pose proof (exit_limit _ _ _ Area);
    assert (Read : accessible S64 (at_slot s d) v = true) by (apply (exit_map _ _ _ Area); left; unfold at_slot; lia);
    pose proof (Z.div_mod (stack s) 16 ltac:(lia)); pose proof (Z.div_mod d 8 ltac:(lia));
    destruct (stack_array_word w md c v (at_slot s d) Ready Sep ltac:(unfold stack_slack,at_slot,base,s in *; lia)
      ltac:(unfold at_slot,base,s in *; lia) ltac:(unfold at_slot,s in *; lia)
      ltac:(apply Z.mod_divide; [lia|exists (2*(stack s/16)-d/8); unfold at_slot; lia]) Read) as [Word Safe];
    split; [split; [exact Word|now left]|]; split; [intros q [->|[Bad _]]; [exact Safe|contradiction]|contradiction].
Qed.
