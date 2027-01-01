(** A file has a name for every cache the collector protects. A private
    name may change from one file to the next, but the cache and the
    [[origin]] records must stay the same across a call. *)
From Stdlib Require Import List String Bool ZArith Permutation.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax.
From Backend Require Import Layout Amd64Machine Amd64Checks SelectTerms SelectRuntime
  ImageViews ImageEnvironment ImageRows ImageShift.
Import ListNotations.
Local Open Scope Z_scope.

(** The check compares printed names. Equal IR names always print
    alike, so the stronger check also rules out duplicate IR keys. *)
Lemma cache_hit T i n p : unique (map (fun q => name_text (fst q)) (caches T i)) = true ->
  In (n,p) (caches T i) -> cache_at T i n = Some p.
Proof.
  intros U Here. pose proof (single _ _ _ U Here) as Only.
  assert (Narrow : forall xs : list (name * (cache * bool)),
    filter (fun q => name_eqb n (fst q)) xs =
    filter (fun q => name_eqb n (fst q))
      (filter (fun q => String.eqb (name_text n) (name_text (fst q))) xs)).
  { induction xs as [|[k v] xs IH]; [reflexivity|]. cbn [filter fst].
    destruct (String.eqb _ _) eqn:E; cbn [filter fst]; [now rewrite <- IH|].
    destruct (name_eqb n k) eqn:K; [|exact IH]. apply term_eqb_eq in K. subst k.
    rewrite String.eqb_refl in E. discriminate. }
  unfold cache_at. rewrite Narrow. cbn [fst] in Only. rewrite Only.
  cbn [filter fst]. unfold name_eqb. now rewrite term_eqb_refl.
Qed.

Lemma cache_rows T i p : unique (map (fun q => name_text (fst q)) (caches T i)) = true ->
  has_row (cache_at T i) p <-> exists r, In r (inventory T) /\ data r = Some p.
Proof.
  intro U. split.
  - intros [n Hit]. unfold cache_at in Hit.
    destruct (filter _ _) as [|[k q] [|y ys]] eqn:E; try discriminate. injection Hit as <-.
    assert (In (k,q) (filter (fun t => name_eqb n (fst t)) (caches T i))) by (rewrite E; now left).
    apply filter_In in H as [Here _]. unfold caches in Here. apply in_flat_map in Here as (r & R & Hit).
    exists r. split; [exact R|]. destruct (data r); [|contradiction]. destruct Hit as [Hit|[]]. now injection Hit as _ ->.
  - intros (r & R & D). exists (cache_name T i r). apply cache_hit; [exact U|].
    unfold caches. apply in_flat_map. exists r. split; [exact R|]. rewrite D. now left.
Qed.

Lemma checked_caches T H i md : candidate T H i md <> None ->
  unique (map (fun q => name_text (fst q)) (caches T i)) = true.
Proof.
  unfold candidate. destruct (_ && _)%bool eqn:Ok; [|contradiction].
  rewrite !andb_true_iff in Ok. tauto.
Qed.

(** Each file can list its own records first. Only the two addresses
    in a record matter to the collector. *)
Definition records (xs : origin_rows) := map (fun p => (snd (fst p),snd p)) xs.
Lemma origin_record xs o info : has_origin xs o info <-> In (o,info) (records xs).
Proof.
  unfold records,has_origin. rewrite in_map_iff. split.
  - intros [k InRow]. exists (k,o,info). now split.
  - intros ([[k a] b] & Eq & InRow). injection Eq as <- <-. now exists k.
Qed.

Section Files.
Context {count : nat} (T : table) (index : Fin.t count -> nat) (w : world).
Variable valid : Fin.t count -> string -> machine -> Prop.
Variable loan : Fin.t count -> function_call -> string -> machine -> Prop.
Hypothesis Checked : forall i, unique (map (fun q => name_text (fst q)) (caches T (index i))) = true.
Hypothesis Common : forall i j,
  Permutation (records (origins T (index i))) (records (origins T (index j))).

Definition seed i := World (valid i) (loan i) (represents_memory w) (lock_state w)
  (getter_pair w) (data_cache w) (origin_table w) (singleton w) (function_lower w)
  (outside_function w) (issued w) (fast_object w) (imported w) (imported_data_names w) (registered_frame w) (local_space w).

Definition views_of : @views count.
Proof.
  refine (Views (view_of T 0 w) (fun i => valid_call (view_of T (index i) (seed i))) loan
    (fun i => cache_at T (index i)) (fun i => imports T (index i)) (fun i => origins T (index i)) _ _).
  - intros i j p. rewrite (cache_rows _ _ _ (Checked i)), (cache_rows _ _ _ (Checked j)). reflexivity.
  - intros i j o info. rewrite !origin_record. split; apply Permutation_in; apply Common.
Defined.

Theorem at_view i : at_file views_of i = view_of T (index i) (seed i).
Proof. reflexivity. Qed.
End Files.
