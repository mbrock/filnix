(** The loader moves the executable as a unit but places library
    objects independently. We show that these address changes preserve
    the checks that built each file's environment. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Step Amd64Checks Gimso SelectRuntime.
From Backend Require Plan Abi EmitData.
From Backend Require Import ImageEnvironment.
Import ListNotations.
Local Open Scope Z_scope.

Definition same_kind a b := match a,b with Data _ _,Data _ _ => True | Function _,Function _ => True | _,_ => False end.

Section Shift.
Variables (L : layout) (T : table).
Hypothesis Ok : admissible L T.
Let T' := relocate L T.
Let sh := shift L.

Lemma kind r : In r (inventory T) -> same_kind (value r) (value (sh r)).
Proof.
  intro R. pose proof (proj2 (proj2 (proj2 Ok)) r R) as A. unfold sh,shift. cbn. destruct (provider r).
  - destruct (value r); exact I.
  - destruct (value r); [destruct (library L (key r))|]; exact I.
Qed.

Lemma filter_map {A} (f : A -> A) p xs : (forall x, In x xs -> p (f x) = p x) -> filter p (map f xs) = map f (filter p xs).
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. intro Same. cbn. rewrite (Same x (or_introl eq_refl)).
  rewrite IH by (intros y Y; apply Same; now right). destruct (p x); reflexivity.
Qed.

Lemma rows_shift i : rows T' i = map sh (rows T i).
Proof. unfold rows. cbn. apply filter_map. reflexivity. Qed.

Lemma named_shift rs n : named (map sh rs) n = option_map sh (named rs n).
Proof. unfold named. rewrite filter_map by reflexivity. destruct (filter _ rs) as [|x [|y ys]]; reflexivity. Qed.

Lemma flat_names {A B C} (h : A -> A) (f g : A -> list B) (k : B -> C) (xs : list A) :
  (forall x, In x xs -> map k (f (h x)) = map k (g x)) -> map k (flat_map f (map h xs)) = map k (flat_map g xs).
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. intro Same. cbn. rewrite !map_app.
  rewrite (Same x (or_introl eq_refl)), IH by (intros y Y; apply Same; now right). reflexivity.
Qed.

Lemma label_names i : map fst (names T' i) = map fst (names T i).
Proof.
  unfold names. rewrite !map_app. f_equal; [cbn; rewrite map_map; reflexivity|].
  clear Ok.
  unfold library_labels. cbn [inventory T' relocate]. apply (flat_names sh _ _ fst _).
  intros x X. unfold sh,shift in *. cbn in *.
  destruct (provider x) eqn:P; [reflexivity|].
  destruct (value x); [destruct (library L (key x))|]; cbn; [|reflexivity]. unfold cache_name,visible,owns,reads. cbn. rewrite P. reflexivity.
Qed.

Lemma shared_shift : shared T' = map sh (shared T).
Proof.
  unfold shared. cbn [inventory T' relocate]. apply filter_map. intros x X. pose proof (kind x X) as K.
  unfold required. change (readers (sh x)) with (readers x). destruct (value x), (value (sh x)); try contradiction; reflexivity.
Qed.

Lemma base_shift r : In r (inventory T) -> valid_base r = true -> valid_base (sh r) = true.
Proof.
  intros R B. destruct Ok as (Pos & Align & _ & Rows). specialize (Rows r R). unfold valid_base in *. unfold sh,shift,pointer in *. cbn in *.
  assert (Even : forall b, Z.even b = true -> Z.even (bias L + b) = true).
  { intros b E. rewrite Z.even_add,E. apply Z.mod_divide in Align; [|lia]. destruct Align as [k ->].
    replace (k*16) with (2*(k*8)) by lia. now rewrite Z.even_mul. }
  destruct (provider r).
  - destruct (value r); cbn in *; rewrite !andb_true_iff in *; rewrite ?Z.leb_le, ?Z.ltb_lt, ?Z.eqb_eq in *.
    + destruct B as [[[A C] E] M]. repeat split; try lia; auto.
    + destruct B as [[[A C] E] M]. repeat split; try lia; auto. rewrite Z.add_mod, Align, M by lia. reflexivity.
  - assert (Half : forall b, b mod 2 = 0 -> Z.even b = true).
    { intros b Par. apply Zeven_bool_iff. apply Zeven_ex_iff. apply Z.mod_divide in Par; [|lia]. destruct Par as [k ->]. exists k. lia. }
    destruct Rows as (_ & Rows). destruct (value r).
    + destruct (library L (key r)) as [h so]. cbn in *. destruct Rows as [Range Par].
      rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt. repeat split; try lia. now apply Half.
    + cbn in *. destruct Rows as [Range Par]. rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt, Z.eqb_eq. repeat split; try lia.
      apply Half. apply Z.mod_divide in Par; [|lia]. destruct Par as [k ->]. replace (k*8) with (k*4*2) by lia. apply Z.mod_mul. lia.
Qed.

Lemma coherent_shift : coherent T = true -> coherent T' = true.
Proof.
  unfold coherent. rewrite !andb_true_iff. intros [U [B _]]. repeat split.
  - rewrite shared_shift, map_map. exact U.
  - cbn [inventory T' relocate]. rewrite forallb_forall in *. intros x X. apply in_map_iff in X as (r & <- & R). apply base_shift; auto.
  - exact (proj1 (proj2 (proj2 Ok))).
Qed.

Lemma cache_names i : map (fun p => name_text (fst p)) (caches T' i) = map (fun p => name_text (fst p)) (caches T i).
Proof.
  unfold caches. cbn [inventory T' relocate]. apply (flat_names sh _ _ _ _).
  intros x X. pose proof (kind x X) as K. unfold data. destruct (value x), (value (sh x)); try contradiction; reflexivity.
Qed.

Lemma address_shift i s x : at_address T i s x = true -> at_address T' i s (bias L + x) = true.
Proof.
  unfold at_address. cbn [labels T' relocate outside]. rewrite !andb_true_iff. intros [Out Hit]. split; [exact Out|]. revert Hit.
  assert (F : forall xs, filter (fun p => String.eqb s (fst p)) (map (place L T) xs) =
    map (place L T) (filter (fun p => String.eqb s (fst p)) xs)).
  { induction xs as [|y ys IH]; [reflexivity|]. cbn. rewrite IH. destruct (String.eqb s (fst y)); reflexivity. }
  rewrite F. destruct (filter _ (labels T i)) as [|[k y] [|q qs]] eqn:E; try discriminate.
  assert (In (k,y) (filter (fun p => String.eqb s (fst p)) (labels T i))) by (rewrite E; now left).
  apply filter_In in H as [_ Key]. apply String.eqb_eq in Key. cbn in Key. subst k.
  cbn. apply negb_true_iff in Out. rewrite Out, !Z.eqb_eq. lia.
Qed.

Lemma fits_shift i r : In r (inventory T) -> visible i r = true -> fits T i r = true -> fits T' i (sh r) = true.
Proof.
  intros R Seen. pose proof (kind r R) as K. unfold fits. change (owns i (sh r)) with (owns i r). change (reads i (sh r)) with (reads i r).
  change (key (sh r)) with (key r). rewrite !andb_true_iff. intros [No Addr]. split; [exact No|].
  unfold sh,shift,pointer in *. cbn in *. destruct (provider r) eqn:P.
  - destruct (value r); cbn in *.
    + destruct (reads i r); [reflexivity|]. cbn in *. apply andb_true_iff in Addr as [A B].
      apply andb_true_iff. split; [|now apply address_shift].
      replace (bias L + payload_base pair - 16) with (bias L + (payload_base pair - 16)) by lia. now apply address_shift.
    + replace (bias L + lower - 16) with (bias L + (lower - 16)) by lia. now apply address_shift.
  - unfold visible,owns in Seen. rewrite P in Seen. cbn in Seen. rewrite Seen.
    destruct (value r); [destruct (library L (key r))|]; reflexivity.
Qed.

Lemma item_shift md i it : item_ok md i (rows T i) it = true -> item_ok md i (rows T' i) it = true.
Proof.
  rewrite rows_shift.
  assert (Named : forall n r, named (rows T i) n = Some r -> In r (inventory T)).
  { intros n r N. unfold named in N. destruct (filter _ _) as [|x [|y ys]] eqn:E; try discriminate. injection N as ->.
    assert (In r (filter (fun r => name_eqb n (key r)) (rows T i))) by (rewrite E; now left).
    apply filter_In in H as [H _]. unfold rows in H. now apply filter_In in H. }
  assert (Target : forall n, copy_ok md i (rows T i) n = true -> copy_ok md i (map sh (rows T i)) n = true).
  { intro n. unfold copy_ok. rewrite named_shift. destruct (named (rows T i) n) as [r|] eqn:N; [|discriminate]. cbn [option_map].
    pose proof (kind r (Named n r N)) as K. change (owns i (sh r)) with (owns i r). change (reads i (sh r)) with (reads i r).
    destruct (value r), (value (sh r)); try contradiction; auto. }
  destruct it as [f| |n lk al items|]; try (intro; exact H); cbn [item_ok].
  - rewrite !forallb_forall. intros All b B. specialize (All b B). rewrite forallb_forall in *. intros ins I. specialize (All ins I).
    destruct ins as [d k o xs| | | | | | | | | | ]; try exact All. destruct k; try exact All. destruct o; try exact All.
    destruct xs as [|[| |n] [|y ys]]; try exact All.
    now apply Target.
  - rewrite named_shift. destruct (EmitData.linkage_flags lk) as [[tag fs]|]; [|exact (fun H => H)].
    destruct (named (rows T i) n) as [r|] eqn:N; [|discriminate]. cbn [option_map].
    change (owns i (sh r)) with (owns i r). change (readers (sh r)) with (readers r). rewrite !andb_true_iff. intros [[[Own Tag] Kind] Refs].
    split.
    + split; [now split|]. unfold sh,shift,owns in *. cbn. destruct (provider r); [|discriminate]. destruct (value r); exact Kind.
    + rewrite forallb_forall in *. intros x X. specialize (Refs x X). destruct x; try exact Refs. now apply Target.
Qed.

Theorem moved H i md : candidate T H i md <> None -> candidate T' H i md <> None.
Proof.
  unfold candidate. destruct (_ && _)%bool eqn:Checks; [|contradiction]. intros _.
  rewrite !andb_true_iff in Checks. destruct Checks as [[[[[[A B] C] D] E] F] G].
  assert (Rows : forall r, In r (rows T i) -> In r (inventory T)) by (intros r R; unfold rows in R; now apply filter_In in R).
  replace (_ && _)%bool with true; [discriminate|]. symmetry. rewrite !andb_true_iff. repeat split.
  - now rewrite label_names.
  - rewrite rows_shift, map_map. exact B.
  - now apply coherent_shift.
  - now rewrite cache_names.
  - rewrite rows_shift. rewrite forallb_forall in *. intros x X. apply in_map_iff in X as (r & <- & R). apply fits_shift; auto. unfold rows in R. now apply filter_In in R.
  - rewrite forallb_forall in *. intros it I. apply item_shift. auto.
  - unfold functions in *. cbn [inventory T' relocate]. rewrite filter_map.
    + rewrite forallb_forall in G |- *. intros x X. apply in_map_iff in X as (r & <- & R). exact (G r R).
    + intros r _. unfold shift. cbn. destruct (provider r),(value r); reflexivity.
Qed.
End Shift.

Theorem layouts : layout_claim.
Proof. intros T H i md L Ok. now apply moved. Qed.
