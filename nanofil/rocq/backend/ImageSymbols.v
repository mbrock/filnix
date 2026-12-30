(** Each file must be able to name the objects the collector protects,
    even if it never reads them. We check the executable's labels in
    every file and add the library labels when the loader runs. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Layout Amd64Word Amd64Machine Amd64Flow Amd64Procedure
  Amd64Checks Gimso SelectRuntime ImageEnvironment ImageRows ImageShift Service ImageServices.
Import ListNotations.
Local Open Scope Z_scope.

Definition placed_row T i r := match provider r with
  | None => true
  | Some _ => match value r with
    | Data g _ => let s := name_text (cache_name T i r) in
      at_address T i (".LpizlonatedGP_" ++ s)%string (address g) &&
      at_address T i (data_object_symbol s) (payload_base g-16)
    | Function b => at_address T i (function_object_symbol (name_text (key r))) (b-16) end end.
Definition symbols_ok T i := unique (map fst (names T i)) && forallb (placed_row T i) (inventory T).

Lemma symbols_move T L i : symbols_ok T i = true -> symbols_ok (relocate L T) i = true.
Proof.
  unfold symbols_ok. rewrite label_names, !andb_true_iff, !forallb_forall.
  intros [Unique All]. split; [exact Unique|]. intros y Y. apply in_map_iff in Y as (r & <- & R).
  specialize (All r R). unfold placed_row in *. change (provider (shift L r)) with (provider r).
  change (cache_name (relocate L T) i (shift L r)) with (cache_name T i r).
  change (key (shift L r)) with (key r). unfold shift at 1. cbn [value].
  destruct (provider r); [|reflexivity]. destruct (value r) as [g ro|b]; cbn [address payload_base].
  - apply andb_true_iff in All as [GP DO]. apply andb_true_iff. split; [now apply address_shift|].
    rewrite <- Z.add_sub_assoc. now apply address_shift.
  - rewrite <- Z.add_sub_assoc. now apply address_shift.
Qed.

Lemma library_symbol T i s a : unique (map fst (names T i)) = true ->
  In (s,a) (library_labels T i) -> symbol T i s = Some a.
Proof.
  intros U Here. unfold symbol. change s with (fst (s,a)) at 1.
  rewrite (single _ _ (s,a) U); [reflexivity|]. unfold names. apply in_or_app. now right.
Qed.

Theorem function_symbol T i n b : symbols_ok T i = true -> lower T n = Some b ->
  symbol T i (function_object_symbol (name_text n)) = Some (b-16).
Proof.
  unfold symbols_ok,lower. rewrite andb_true_iff,forallb_forall. intros [U All].
  destruct (named (functions T) n) as [r|] eqn:N; [|discriminate].
  destruct (named_function _ _ _ N) as (R & <- & x & V). cbn [option_map]. unfold pointer. rewrite V.
  injection 1 as <-. specialize (All r R). unfold placed_row in All. rewrite V in All.
  destruct (provider r) eqn:P; [now apply at_spec|]. apply library_symbol; [exact U|].
  unfold library_labels. apply in_flat_map. exists r. split; [exact R|]. rewrite P,V. now left.
Qed.

Theorem cache_symbols T i n g ro : symbols_ok T i = true -> cache_at T i n = Some (g,ro) ->
  symbol T i (".LpizlonatedGP_" ++ name_text n)%string = Some (address g) /\
  symbol T i (data_object_symbol (name_text n)) = Some (payload_base g-16).
Proof.
  unfold symbols_ok,cache_at. rewrite andb_true_iff,forallb_forall. intros [U All].
  destruct (filter _ _) as [|[k p] [|t ts]] eqn:E; try discriminate. injection 1 as ->.
  assert (In (k,(g,ro)) (filter (fun q => name_eqb n (fst q)) (caches T i))) by (rewrite E; now left).
  apply filter_In in H as [Here Eq]. apply term_eqb_eq in Eq. cbn in Eq. subst n.
  unfold caches in Here. apply in_flat_map in Here as (r & R & Hit). unfold data in Hit.
  destruct (value r) eqn:V; [|contradiction]. destruct Hit as [Hit|[]]. injection Hit as <- -> ->.
  specialize (All r R). unfold placed_row in All. rewrite V in All. destruct (provider r) eqn:P.
  - apply andb_true_iff in All as [GP DO]. split; now apply at_spec.
  - split; apply library_symbol; try exact U; unfold library_labels; apply in_flat_map;
      exists r; split; try exact R; rewrite P,V; cbn; auto.
Qed.

(** The loader must leave room for both words of the cache. Finding
    its label alone does not rule out wraparound on the second load. *)
Lemma cache_words T H i n g ro : symbols_ok T i = true -> cache_at T i n = Some (g,ro) ->
  0 <= address g -> address g + 16 <= size_modulus S64 ->
  let gp := (".LpizlonatedGP_" ++ name_text n)%string in
  linked_word (runtime T H i) gp 0 = Some (address g) /\
  linked_word (runtime T H i) gp 8 = Some (address g + 8).
Proof.
  intros Check Row Lo Hi gp. destruct (cache_symbols _ _ _ _ _ Check Row) as [Addr _].
  unfold linked_word,gp. cbn [symbol_address runtime]. rewrite Addr.
  rewrite (proj2 (Z.leb_le _ _) Lo), (proj2 (Z.leb_le (address g+0+8) (size_modulus S64)) ltac:(lia)),
    (proj2 (Z.leb_le (address g+8+8) (size_modulus S64)) ltac:(lia)), Z.add_0_r. now split.
Qed.

(** We use the library contract only after relocation. In particular,
    a compiled getter need not have an answer in the library. *)
Theorem loaded_file T L H i md w : admissible L T -> candidate T H i md <> None ->
  let D := relocate L T in hello_service D i w H ->
  let rt := runtime D (graft D H) i in let ge := mkGenv md (globals D i) free_res in
  honest (view_of D i w) rt /\ environment_of md rt ge /\
  forall r, In r (rows T i) -> lookup (key r) (ge_globals ge) = Some (pointer (shift L r)).
Proof.
  intros Ok Cand D Service rt ge.
  assert (Built : candidate D (graft D H) i md = Some (ge,rt)).
  { pose proof (layouts _ _ _ _ _ Ok Cand) as Moved. change (candidate D H i md <> None) in Moved.
    unfold candidate in Moved |- *. destruct (_ && _)%bool; [reflexivity|contradiction]. }
  destruct (extended _ _ _ _ _ _ _ Built Service) as [Honest Env]. split; [exact Honest|]. split; [exact Env|].
  intros r Row. apply (rows_lookup _ _ _ _ _ _ (shift L r) Built).
  unfold D. rewrite rows_shift. now apply in_map.
Qed.
