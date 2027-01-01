(** A loader record can contain more [[shadow]] words than its object
    has pointer slots. Replacing such a list can uncover a word from
    another record. We show that the combined memory passes its check
    when every record for a patched table fits in that table. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Values Memory.
From Nanofil Require Renew.
From Backend Require Import Frozen ColdMemory.
From Backend Require FrozenCold ColdScan ColdAliases ColdTable HeapCheck SelectCrossEdge.
Import ListNotations.
Local Open Scope Z_scope.

(** The loader replaces every row with a matching base, including
    duplicates. We need no bound on rows that it leaves alone. *)
Definition bounded (data : list object) (ps : list patch) :=
  forall p ws u t bs old, In (p,ws) ps -> In (p,u,t,bs,old) data -> (length old <= length ws)%nat.

(** ## Reading the patched store

    The store indexes eight bytes by one positive key. A table starts
    on a word boundary above the first eight bytes, so its keys cannot
    collide with those of a disjoint table. *)
Local Lemma outside q vs s x : 8 <= q -> q mod 8 = 0 -> 8 <= x ->
  x < q \/ q + 8 * Z.of_nat (length vs) <= x ->
  M.find (index x) (words q vs s) = M.find (index x) s.
Proof.
  revert q s. induction vs as [|v vs IH]; intros q s Pos Aligned X Away; [reflexivity|].
  cbn [length] in Away. rewrite Nat2Z.inj_succ in Away. cbn [words].
  rewrite IH; [|lia|rewrite Z.add_mod by lia; now rewrite Aligned|lia|lia].
  apply M.gso. unfold index. intro Eq. apply (f_equal Z.pos) in Eq.
  pose proof (Z.div_mod x 8 ltac:(lia)). pose proof (Z.mod_pos_bound x 8 ltac:(lia)).
  pose proof (Z.div_mod q 8 ltac:(lia)). rewrite !Z2Pos.id in Eq by lia. lia.
Qed.

Local Lemma same_key q vs x s t : M.find (index x) s = M.find (index x) t ->
  M.find (index x) (words q vs s) = M.find (index x) (words q vs t).
Proof.
  revert q s t. induction vs as [|v vs IH]; intros q s t Eq; [exact Eq|].
  apply IH. destruct (Pos.eq_dec (index x) (index q)) as [Same|Ne].
  - now rewrite Same,!M.gss.
  - now rewrite !M.gso by exact Ne.
Qed.

Local Lemma inside p ws x s t : 8 <= p -> p mod 8 = 0 -> p <= x < p + 8 * Z.of_nat (length ws) ->
  M.find (index x) (words p ws s) = M.find (index x) (words p ws t).
Proof.
  revert p s t. induction ws as [|w ws IH]; intros p s t Pos Aligned X; cbn [length] in X; [lia|].
  rewrite Nat2Z.inj_succ in X. cbn [words]. destruct (Z_lt_ge_dec x (p+8)).
  - apply same_key. pose proof (Z.div_mod x 8 ltac:(lia)). pose proof (Z.mod_pos_bound x 8 ltac:(lia)).
    pose proof (Z.div_mod p 8 ltac:(lia)). assert (index x = index p) as -> by (unfold index; f_equal; lia).
    now rewrite !M.gss.
  - apply IH; [lia|rewrite Z.add_mod by lia; now rewrite Aligned|lia].
Qed.

(** ## Reading the shadow map

    The payload writes go straight into the store. The loader first
    patches the shadow lists in the records, then writes those lists
    in reverse record order. We follow each record at its own base. *)
Local Definition update ps (r : object) := let '(b,u,t,bs,old) := r in
  (b,u,t,bs,fold_right (fun '(p,ws) rest => if b =? p then ws else rest) old (ps : list patch)).

Local Lemma records data ps : shadows data ps = map (update ps) data.
Proof.
  induction ps as [|[p ws] ps IH].
  - unfold shadows. cbn [fold_right]. symmetry. rewrite <- (map_id data) at 2.
    apply map_ext. now intros [[[[b u] t] bs] old].
  - cbn [shadows fold_right]. fold (shadows data ps).
    rewrite IH,map_map. apply map_ext. now intros [[[[b u] t] bs] old].
Qed.

Local Lemma found data ps b : ColdAliases.row (shadows data ps) b =
  option_map (update ps) (ColdAliases.row data b).
Proof.
  rewrite records. unfold ColdAliases.row. induction data as [|[[[[p u] t] bs] old] data IH]; [reflexivity|].
  cbn [map find update base]. destruct (p =? b); [reflexivity|exact IH].
Qed.

Local Lemma classify_same data ps hs b : classify (shadows data ps) hs b = classify data hs b.
Proof.
  unfold classify. fold (ColdAliases.row (shadows data ps) b) (ColdAliases.row data b).
  rewrite found. now destruct (ColdAliases.row data b) as [[[[[p u] t] bs] old]|].
Qed.

Local Lemma choice ps b u t bs old : let vs := snd (update ps (b,u,t,bs,old)) in
  In (b,vs) ps \/ (vs = old /\ forall ws, ~ In (b,ws) ps).
Proof.
  induction ps as [|[q zs] ps IH]; [now right|]. cbn [update snd fold_right] in *.
  destruct (b =? q) eqn:E.
  - apply Z.eqb_eq in E. subst. left. now left.
  - apply Z.eqb_neq in E. destruct IH as [Hit|[Eq Miss]]; [left; now right|].
    right. split; [exact Eq|]. intros ws [Bad|Hit]; [congruence|now apply (Miss ws)].
Qed.

Local Definition shadow (data : list object) :=
  fold_right (fun '((b,_,_,_,ws) : object) => words b ws) (M.empty Z) data.

Section Table.
Context (ps : list patch) (p : Z) (ws : list Z) (x : Z).
Hypothesis Here : In (p,ws) ps.
Hypothesis Range : p <= x < p + 8 * Z.of_nat (length ws).
Hypothesis Aligned : forall q vs, In (q,vs) ps -> 8 <= q /\ q mod 8 = 0.
Hypothesis Same : forall vs, In (p,vs) ps -> ws = vs.
Hypothesis Away : forall q vs, In (q,vs) ps -> p <> q -> x < q \/ q + 8 * Z.of_nat (length vs) <= x.

Local Lemma payload_word s : M.find (index x) (payload s ps) = M.find (index x) (words p ws s).
Proof.
  pose proof (Aligned _ _ Here) as [Pos A].
  induction ps as [|[q vs] rest IH]; [contradiction|]. cbn [payload fold_right].
  destruct (Z.eq_dec p q) as [<-|Ne].
  - rewrite <- (Same vs (or_introl eq_refl)). now apply inside.
  - destruct (Aligned q vs (or_introl eq_refl)) as [Q B].
    rewrite outside by (try lia; exact (Away q vs (or_introl eq_refl) Ne)).
    destruct Here as [Bad|Here]; [congruence|]. apply IH; auto; intros; eauto with datatypes.
Qed.

(** An unrelated row writes the same words into both maps. For a
    different table, neither the old list nor its replacement reaches
    this key. This is where we use the bound on the old list. *)
Local Lemma shadow_word data : bounded data ps ->
  M.find (index x) (shadow (shadows data ps)) = M.find (index x) (shadow (shadows data [(p,ws)])).
Proof.
  rewrite !records. pose proof (Aligned _ _ Here) as [Pos A].
  induction data as [|[[[[b u] t] bs] old] data IH]; intro Bound; [reflexivity|].
  specialize (IH (fun q vs h tag bytes zs Q R => Bound q vs h tag bytes zs Q (or_intror R))).
  pose proof (choice ps b u t bs old) as Pick.
  cbn [map update snd shadow fold_right] in Pick |- *.
  destruct (b =? p) eqn:E.
  - apply Z.eqb_eq in E. subst b. destruct Pick as [Hit|[_ Miss]]; [|now apply (Miss ws) in Here].
    rewrite <- (Same _ Hit). now apply same_key.
  - apply Z.eqb_neq in E. destruct Pick as [Hit|[Eq _]]; [|rewrite Eq; now apply same_key].
    destruct (Aligned _ _ Hit) as [Q B]. pose proof (Away _ _ Hit (not_eq_sym E)) as Far.
    pose proof (Bound _ _ _ _ _ _ Hit (or_introl eq_refl)) as Short.
    rewrite !outside by lia. exact IH.
Qed.

Local Lemma agree data hs s : bounded data ps ->
  matches (FrozenCold.logical data hs s (Some (p,ws))) (logical data hs s ps) x = true.
Proof.
  intro Bound. unfold matches. apply andb_true_iff. split.
  - apply Z.eqb_eq. change (byte_at (payload s ps) x = byte_at (words p ws s) x).
    unfold byte_at. now rewrite payload_word.
  - change (cap_eqb (m_aux (memory (shadows data ps) hs (payload s ps)) x)
      (m_aux (memory (shadows data [(p,ws)]) hs (words p ws s)) x) = true).
    cbn [memory m_aux]. fold (shadow (shadows data ps)) (shadow (shadows data [(p,ws)])).
    rewrite (shadow_word _ Bound). destruct (x mod 8 =? 0); [|reflexivity].
    destruct (M.find _ _) as [b|]; [|reflexivity]. rewrite !classify_same. apply Renew.cap_eqb_refl.
Qed.
End Table.

(** ## Using the loader's scan

    Each successful provider check already pins down the bounds of its
    live table. The scan also checks the read-only flag and keeps the
    table apart from the other objects. *)
Section Scan.
Context {count : nat} (raw : Fin.t count -> SelectCrossEdge.file).
Local Lemma shape locate relocate V names T data hs s frames gs ps p ws :
  ColdScan.inventory raw locate relocate V names T data hs s frames gs = Some ps -> In (p,ws) ps ->
  (8 <= p /\ p mod 8 = 0) /\ exists i,
  object_region (global_id p) (map region_of data) =
    Some (mkRegion i (p + 8 * Z.of_nat (length ws)) GlobalData Live).
Proof.
  intros Rows Hit.
  destruct (ColdScan.origin raw locate relocate V names T data hs s frames gs ps p ws Rows Hit)
    as (i & n & j & q & g & a & its & k & _ & _ & _ & -> & Start).
  unfold FrozenCold.start,FrozenCold.test_array,FrozenCold.cold in Start. cbv zeta in Start.
  rewrite !andb_true_iff in Start. destruct Start as [[_ [[[[[[_ Source] Size] _] _] _] _]] _].
  unfold FrozenCold.global_ok in Source. rewrite !andb_true_iff in Source.
  destruct Source as [[[[[[[Pos _] Align] _] _] _] _] Row].
  apply Z.leb_le in Pos. apply Z.eqb_eq in Align,Size. split; [split; lia|].
  rewrite (proj2 (FrozenCold.regions _ _ _ _)) in Row. change (m_regions (memory data hs s)) with (map region_of data) in Row.
  destruct (object_region _ _) as [[id u kind life]|] eqn:Get in Row; [|discriminate].
  destruct kind,life; try discriminate. rewrite !andb_true_iff in Row. destruct Row as [[End _] _].
  apply Z.eqb_eq in End. exists id. now rewrite Get,length_map,<- Size,End.
Qed.

(** The length bound suffices for the existing comparison. A longer
    list can also pass when its extra words hide no conflicting value. *)
Theorem from_scan locate relocate V names T data hs s frames gs start xs ps :
  ColdScan.inventory raw locate relocate V names T data hs s frames gs = Some ps ->
  ColdScan.check raw locate relocate V names T data hs s frames gs start xs = true ->
  bounded data ps -> ColdMemory.check data hs s ps = true.
Proof.
  intros Rows Scan Bound.
  destruct (ColdScan.accepted raw locate relocate V names T data hs s frames gs start xs Scan)
    as (rs & Found & _ & Each).
  rewrite Rows in Found. injection Found as <-.
  pose proof (shape locate relocate V names T data hs s frames gs ps) as Table.
  assert (Aligned : forall q vs, In (q,vs) ps -> 8 <= q /\ q mod 8 = 0).
  { intros q vs Hit. exact (proj1 (Table q vs Rows Hit)). }
  unfold ColdMemory.check. cbv zeta. apply forallb_forall. intros [p ws] Hit.
  assert (Same : forall vs, In (p,vs) ps -> ws = vs).
  { intro vs. pose proof (proj2 (ColdScan.gathered _ _ Rows)) as All.
    intro Other. apply (proj1 (ColdScan.compatible _) (ex_intro _ ps Rows) (p,ws) (p,vs));
      [now apply All|now apply All|reflexivity]. }
  destruct (ColdScan.parts raw V names data start xs p _ (Each _ _ Hit)) as [Own [Aliases _]].
  destruct (proj2 (Table p ws Rows Hit)) as [id At].
  rewrite regions. change (m_regions (memory data hs s)) with (map region_of data).
  rewrite Own,At,Z.eqb_refl,!andb_true_iff. repeat split.
  - apply forallb_forall. intros [q vs] Other. unfold agrees. destruct (p =? q) eqn:E; [|reflexivity].
    apply Z.eqb_eq in E. subst q. rewrite (Same vs Other). now destruct (list_eq_dec Z.eq_dec vs vs).
  - unfold ColdAliases.flag. rewrite found. unfold ColdTable.aliases,ColdAliases.check in Aliases.
    apply andb_true_iff in Aliases as [_ Aliases]. apply andb_true_iff in Aliases as [Read _].
    change (ColdAliases.matches data false (global_id p) true = true) in Read.
    unfold ColdAliases.matches in Read. destruct (ColdAliases.row data _) as [[[[[b u] t] bs] old]|];
      cbn [option_map update] in Read |- *; [now destruct (Z.testbit t 49)|discriminate].
  - unfold HeapCheck.every. apply forallb_forall. intros i Member. apply in_seq in Member.
    apply (agree ps p ws (p + Z.of_nat i) Hit ltac:(lia) Aligned Same); [|exact Bound].
    intros q vs Other Ne. pose proof (ColdScan.disjoint raw locate relocate V names T data hs s frames gs
      start xs ps p ws q vs Scan Rows Hit Other Ne). lia.
Qed.
End Scan.
