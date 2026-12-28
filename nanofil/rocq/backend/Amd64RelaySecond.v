(** The second renewal pass looks for two earlier
    checks that bracket a new one. Only the read
    precedes the first store, so the search cannot
    extend its range. When the store already renews
    the read, the pass protects its source. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckReuse CheckRenew Checks Amd64Patch Amd64Overlay Amd64OverlayValid
  Amd64OverlayRenew Amd64TwinWords Amd64TwinValid Amd64TwinReuse
  Amd64CopyLoop Amd64Relay Amd64RelayNames Amd64RelayDistance Amd64RelayReuse Amd64RelayIndex Amd64RelayRenew.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma relay_no_pair d once :
  d <> 0 ->
  hull_pair (candidates d) nm_empty 3 (TAtom "loop") relay_doms once
    (operand Derived) d 0 8 1 = None.
Proof.
  intro Apart. unfold hull_pair.
  cbn [flat_map candidates rs_k rs_lo rs_hi rs_al rs_p].
  rewrite !Z.sub_0_r, !Z.add_0_l.
  destruct (0 <=? d) eqn:Lo; [|reflexivity].
  apply Z.leb_le in Lo.
  rewrite (proj2 (Z.leb_gt 0 (8 - 8 - d)) ltac:(lia)).
  destruct (d <=? 2 ^ 62); [|reflexivity].
  destruct (pointer_distance once (operand Derived) (Tmp (TAtom "p"))) as [dp|];
    [destruct (dp =? d)|]; reflexivity.
Qed.

Lemma hull_stores info once doms sources used l j removed changes ws :
  hull_insts info once doms sources used l j removed changes
    (map relay_write ws ++ copy_count) = (removed,changes).
Proof.
  revert j. induction ws as [|to ws IH]; [reflexivity|]. intro j. apply IH.
Qed.

Lemma renewing_tail d test ws :
  renewing_readers (stage_blocks d test ws) = renewing_readers (stage_blocks d test []).
Proof.
  unfold renewing_readers.
  cbn [stage_blocks relay_stage relay_loop relay_trip relay_pair relay_load
       fn_blocks fold_left b_insts app].
  induction ws; [reflexivity|exact IHws].
Qed.

Lemma protects_source d info once ws :
  hull_blocks info once relay_depths relay_doms (stage_blocks d renew_test ws) =
    stage_blocks d renew_test ws.
Proof.
  unfold hull_blocks. rewrite stage_preorder, renewing_tail.
  generalize (renew_sources info (stage_blocks d renew_test ws) relay_depths). intro src.
  change (renewing_readers (stage_blocks d renew_test []))
    with (nm_add (TAtom "chk0") tt nm_empty).
  cbn [fold_left stage_blocks relay_stage relay_loop relay_trip fn_blocks
       b_label b_insts hull_insts relay_pair relay_load app renewal_check
       renew_test relay_proof relay_write relay_use].
  change (nm_mem (TAtom "chk0") (nm_add (TAtom "chk0") tt nm_empty)) with true.
  unfold renew_test, relay_proof. change (0 =? 0) with true.
  cbn [negb andb]. rewrite hull_stores. cbn beta iota zeta. now rewrite no_edits.
Qed.

Lemma keeps_both d uses ws :
  d <> 0 ->
  hull_blocks (stage_info d uses) (pair_once d) relay_depths relay_doms
    (both_checks d ws) = both_checks d ws.
Proof.
  intro Apart. unfold hull_blocks.
  rewrite relay_sources. unfold both_checks at 1 2. rewrite stage_preorder, renewing_tail.
  change (renewing_readers (stage_blocks d (second_check None) [])) with (@nm_empty unit).
  cbn [fold_left both_checks stage_blocks relay_stage relay_loop relay_trip fn_blocks
       b_label b_insts hull_insts relay_pair relay_load app second_check renewal_check].
  change (Tmp (TAtom "p")) with (operand Base).
  change (Tmp (TAtom "a")) with (operand Derived).
  change (renewable_access (Let (TAtom "y") L (RawLoad LdL 0) [Tmp (TAtom "chk0")])
    (TAtom "chk0")) with true.
  change (renewable_access (relay_write Derived) (TAtom "chk1")) with true.
  change (nm_mem (TAtom "chk0") (@nm_empty unit)) with false.
  change (nm_mem (TAtom "chk1") (@nm_empty unit)) with false.
  cbn [andb negb].
  rewrite !stage_address, relay_candidates. cbn [delta].
  change (hull_pair (candidates d) nm_empty 0 (TAtom "loop") relay_doms
    (pair_once d) (operand Base) 0 0 8 1) with (@None (name * name)).
  cbn beta iota zeta.
  change (0 + 1 + 1 + 1) with 3. rewrite relay_no_pair by exact Apart.
  cbn [relay_write relay_use]. rewrite hull_stores. cbn beta iota zeta.
  now rewrite no_edits.
Qed.

(** ## The input to narrowing

    Both renewal modes that allow a constant
    displacement now produce the same loop. The
    extra search in hull mode changes no instruction. *)

Definition nonlocal_renewal dist := dist = RNAny \/ dist = RNHull.

Lemma renew_second d uses ws :
  hull_blocks (stage_info d uses) (pair_once d) relay_depths relay_doms
    (stage_blocks d (renew_form d) ws) = stage_blocks d (renew_form d) ws.
Proof.
  unfold renew_form. destruct (d =? 0) eqn:Zero.
  - apply protects_source.
  - apply Z.eqb_neq in Zero. exact (keeps_both _ _ _ Zero).
Qed.

Lemma renewal_result dist f depths doms info once out :
  nonlocal_renewal dist ->
  setjmp_func f = false -> no_dups (map b_label (fn_blocks f)) = true ->
  dom_depths_intervals (fn_blocks f) = Some (depths,doms) ->
  build_names_info f = info -> single_definitions_fast f = once ->
  renew_pass1 RNAny info once depths doms (fn_blocks f) = out ->
  hull_blocks info once depths doms out = out ->
  renew_checks_func dist f = mkFunc (fn_name f) (fn_linkage f) (fn_ret f) (fn_params f) out.
Proof.
  intros Modes Jump Labels Depths Info Defs Pass Next.
  unfold renew_checks_func. rewrite Jump, Labels, Depths, Info, Defs.
  destruct Modes as [->| ->]; cbn [negb orb renew_distance_pass]; now rewrite Pass, ?Next.
Qed.

Lemma pair_definition d ws :
  single_definitions_fast (relay_stage d (second_check None) ws) = pair_once d.
Proof. exact (stage_definitions d (second_check None) ws). Qed.

Theorem relay_renewed d ws dist :
  nonlocal_renewal dist -> -2147483648 <= d <= 2147483647 ->
  renew_checks_func dist (relay_stage d (second_check None) ws) =
    relay_stage d (renew_form d) ws.
Proof.
  intros Modes Fits. destruct (stage_index d ws) as [uses Index].
  exact (renewal_result dist (relay_stage d (second_check None) ws) relay_depths relay_doms
    (stage_info d uses) (pair_once d) (stage_blocks d (renew_form d) ws) Modes
    (stage_no_jump d (second_check None) ws eq_refl) eq_refl
    (stage_depths d (second_check None) ws) Index (pair_definition d ws)
    (renew_first d uses ws Fits) (renew_second d uses ws)).
Qed.

Theorem forwarded_relay mode dist d ws :
  forwards mode -> nonlocal_renewal dist -> -2147483648 <= d <= 2147483647 ->
  forwarded_module mode dist (relay_inserted d ws) =
    [IFunc (relay_stage d (renew_form d) (map (relay_at d) ws))].
Proof.
  intros Mode Dist Fits. unfold forwarded_module.
  rewrite forward_relay by assumption.
  change (relay_reused d ws) with
    ([IFunc (relay_stage d (second_check None) (map (relay_at d) ws))]).
  unfold renew_checks_module. cbn [map renew_checks_item].
  now rewrite relay_renewed.
Qed.
