(** The register allocator can remove the slot of a temporary
    that lives in a register. A pool slot can serve several
    temporaries, so the emitter keeps it as long as one of them
    spills. We obtain the spill offsets for the allocator's proofs
    from the resulting frame. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Plan PlanTerm Abi Layout Regs Amd64Frame
  Amd64AllocatedState Amd64AllocatedLayout.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Which slots survive register allocation

    A temporary can have a dedicated slot or share a pool slot.
    In the latter case the frame contains both the pool key and
    an alias from the temporary to that key. *)

Definition spill_declared fr n :=
  In (KTmp n) (fr_plain fr) \/
  exists pool i, In (KTmp n, KStorage pool i) (fr_aliases fr) /\
                 In (KStorage pool i) (fr_plain fr).

Local Definition present {A} (m : nmap A) k :=
  exists x, nm_find (key_term k) m = Some x.

Local Lemma added {A} (m : nmap A) k key x :
  present m k \/ k = key -> present (nm_add (key_term key) x m) k.
Proof.
  intros [[v Find]| ->].
  - unfold present. rewrite nm_find_add. destruct (name_eqb _ _); eauto.
  - exists x. now rewrite nm_find_add, term_eqb_refl.
Qed.

Local Lemma used_pool reg als m n k :
  nm_find n reg = None -> present m k \/ In (KTmp n,k) als ->
  present (fold_left (fun m a => if rkey_needs_slot reg (fst a)
                                  then nm_add (key_term (snd a)) tt m else m)
                     als m) k.
Proof.
  intro Spill. revert m. induction als as [|[x y] als IH]; intros m H.
  - destruct H as [Here|[]]. exact Here.
  - cbn [fold_left fst snd]. apply IH.
    destruct H as [Here|[Eq|Later]].
    + left. destruct (rkey_needs_slot reg x); [apply added; now left|exact Here].
    + injection Eq as -> ->. cbn [rkey_needs_slot]. rewrite Spill.
      left. apply added. now right.
    + now right.
Qed.

(** The filter retains the key needed by the spill, even if a
    different occupant of the pool slot has a register. *)
Local Lemma retained_slot fr reg n :
  spill_declared fr n -> nm_find n reg = None ->
  In (KTmp n) (rplain_keys reg fr) \/
  exists pool i, In (KTmp n,KStorage pool i) (fr_aliases fr) /\
                 In (KStorage pool i) (rplain_keys reg fr).
Proof.
  intros [Direct|[pool [i [Alias Plain]]]] Spill.
  - left. unfold rplain_keys. apply filter_In. split; [exact Direct|].
    cbn [rkey_needs_slot]. now rewrite Spill.
  - right. exists pool,i. split; [exact Alias|].
    unfold rplain_keys. apply filter_In. split; [exact Plain|].
    destruct (used_pool reg _ nm_empty n _ Spill (or_intror Alias)) as [u Find].
    now rewrite Find.
Qed.

(** ## Placing the slots

    Once the layout assigns a key an offset, it stays in the
    table as the layout adds roots and aliases. The alias pass
    looks up its targets in the table built by the first two
    passes. *)

Local Lemma plain_present ks slots locals off k :
  (forall n size, k <> KLocal n size) ->
  present slots k \/ In k ks ->
  present (fst (fst (fold_left plain_slot ks (slots,locals,off)))) k.
Proof.
  intro NotLocal. revert slots locals off.
  induction ks as [|x ks IH]; intros slots locals off H.
  - destruct H as [Here|[]]. exact Here.
  - cbn [fold_left]. destruct x as [n|n|[| |] i| | | |n size|q|n|n];
      cbn [plain_slot]; apply IH;
      destruct H as [Here|[Eq|Later]]; try (right; exact Later);
      try (left; apply added; auto); try (left; exact Here).
    exfalso. apply (NotLocal n size). now symmetry.
Qed.

Local Lemma roots_preserve ks base slots i k :
  present slots k ->
  present (fst (fold_left (lower_slot base) ks (slots,i))) k.
Proof.
  revert slots i. induction ks as [|x ks IH]; intros slots i Here; [exact Here|].
  cbn [fold_left lower_slot]. apply IH, added. now left.
Qed.

Local Lemma aliases_present als source slots k :
  present slots k \/ (exists y, In (k,y) als /\ present source y) ->
  present (add_alias_slots als source slots) k.
Proof.
  revert slots. induction als as [|[x y] als IH]; intros slots H.
  - destruct H as [Here|[z [[] _]]]. exact Here.
  - cbn [add_alias_slots]. apply IH.
    destruct H as [Here|[z [[Eq|Later] Target]]].
    + left. destruct (nm_find (key_term y) source); [apply added; now left|exact Here].
    + injection Eq as -> ->. destruct Target as [off Find]. rewrite Find.
      left. apply added. now right.
    + right. exists z. auto.
Qed.

(** The actual layout supplies an offset for every declared spill.
    The proof only needs membership in the frame and works even
    when different lifetimes share storage. *)
Theorem allocated_spill p names cmap rm n :
  let rc := build_rctx p names cmap rm in
  spill_declared (pl_frame p) n ->
  nm_find n (rc_reg rc) = None ->
  exists off, slot (rc_cx rc) (KTmp n) = Some off.
Proof.
  intros rc Declared Spill. unfold rc in Spill. rewrite build_rctx_regs in Spill.
  set (reg := build_name_reg_map names O rm nm_empty) in *.
  set (fr := pl_frame p) in *.
  pose proof (retained_slot fr reg n Declared Spill) as Key.
  set (ks := rplain_keys reg fr) in *.
  unfold rc, build_rctx. fold fr reg ks.
  assert (Has : forall k, (forall n size, k <> KLocal n size) -> In k ks ->
    present (fst (fst (fold_left plain_slot ks (nm_empty,nm_empty,0)))) k).
  { intros k Nonlocal InKeys. apply plain_present; auto. }
  destruct (fold_left plain_slot ks (nm_empty,nm_empty,0)) as [[slots locals] used].
  destruct (place_callee_saves _ _ _) as [saves plain].
  set (base := plain + sixteen + eight * Zlength (fr_roots fr)).
  pose proof (roots_preserve (fr_roots fr) base slots 0) as Keep.
  destruct (fold_left (lower_slot base) (fr_roots fr) (slots,0)) as [roots idx].
  apply aliases_present. destruct Key as [Direct|[pool [i [Alias Plain]]]].
  - left. apply Keep, Has; [discriminate|exact Direct].
  - right. exists (KStorage pool i). split; [exact Alias|].
    apply Keep, Has; [discriminate|exact Plain].
Qed.

(** ## Supplying offsets to the allocator

    The allocator's slot function is total, including at indices
    that do not name a temporary. We return zero when no slot exists.
    For a live spill we prove that the function returns a genuine
    offset inside the frame. *)

Definition computed_slot_of rc names i :=
  match nth_error names i with
  | Some n =>
      match slot (rc_cx rc) (KTmp n) with Some off => off | None => 0 end
  | None => 0
  end.

Theorem computed_homes f p rm live :
  let '(tm,cm,rev_names,count) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  let names := rev' rev_names in
  let rc := build_rctx p names cm rm in
  (forall i, In i live -> (i < count)%nat) ->
  (forall i n, In i live -> nm_find n tm = Some i ->
     zmap_find_nat i rm = None -> spill_declared (pl_frame p) n) ->
  numbered_homes rc names rm (computed_slot_of rc names) live.
Proof.
  pose proof (function_numbered f) as Numbered.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Numbered as [Length [Unique [Lookup _]]].
  intros names rc Range Declared. apply build_numbered_homes; [exact Unique|].
  intros i Live.
  assert (Exists : nth_error names i <> None).
  { apply nth_error_Some. unfold names, rev'. rewrite <- rev_alt, length_rev, Length.
    now apply Range. }
  destruct (nth_error names i) as [n|] eqn:Name; [|contradiction].
  exists n. split; [reflexivity|]. intro Spill.
  pose proof (Declared i n Live (proj1 (Lookup i n) Name) Spill) as Key.
  assert (Unmapped : nm_find n (rc_reg rc) = None).
  { unfold rc. rewrite build_rctx_regs.
    rewrite (register_assignment _ _ _ _ _ _ Unique Name (nm_find_empty _ _)).
    exact Spill. }
  destruct (allocated_spill p names cm rm n Key Unmapped) as [off Slot].
  fold rc in Slot. unfold computed_slot_of. fold rc.
  now rewrite Name, Slot.
Qed.

Lemma computed_spill_bounds p names cmap rm live i :
  let rc := build_rctx p names cmap rm in
  let offset := computed_slot_of rc names i in
  Amd64Layout.locals_sized p ->
  numbered_homes rc names rm (computed_slot_of rc names) live ->
  In i live -> zmap_find_nat i rm = None ->
  8 <= offset <= cx_size (rc_cx rc) /\ offset mod 8 = 0.
Proof.
  intros rc offset Locals Homes Live Spill.
  destruct (Homes i Live) as [n [_ Home]].
  unfold numbered_home, numbered_location in Home. rewrite Spill in Home.
  pose proof (Amd64AllocatedHome.home_cases _ _ _ Home) as [_ Slot].
  exact (proj1 (allocated_frame_layout p names cmap rm Locals) (KTmp n) offset Slot).
Qed.
