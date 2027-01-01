(** The first loader row for an object determines its permission.
    We check the globals and arguments against that row. Every shadow
    lookup already uses the same row, even after the loader fills in
    the cold table. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Values Memory Semantics.
From Backend Require Import Amd64Checks SelectTerms Frozen FrozenCold.
From Backend Require InitialCaps ColdPermission PrivateHeap LocatedBindings EntryFinite.
Import ListNotations.
Local Open Scope Z_scope.

Definition row data b := find (fun x => base x =? b) data.
Definition flag data i := match row data (addr i) with
  | Some (_,_,t,_,_) => Z.testbit t 49 | None => false end.
Definition matches data global i read_only :=
  Nat.eqb (generation i) 0 && match row data (addr i) with
  | Some (_,_,t,_,_) => (negb global || Z.testbit t 48) && Bool.eqb read_only (Z.testbit t 49)
  | None => false end.
Definition alias data global p := match ptr_cap p with
  | Obj i => matches data global i false | Ro i => matches data global i true | _ => true end.
Definition check data ge xs := forallb (alias data true) (map snd (ge_globals ge)) &&
  forallb (fun x => match x with WPtr p => alias data false p | _ => true end) xs.

Lemma found data b x : row data b = Some x ->
  object_region (id b) (map region_of data) = Some (region_of x).
Proof.
  unfold row. induction data as [|[[[[p u] t] bs] ws] data IH]; [discriminate|].
  cbn [find base map region_of object_region r_id oid_eqb id addr generation Nat.eqb].
  change (oid_eqb (id p) (id b)) with ((p =? b) && true).
  rewrite andb_true_r. destruct (p =? b); [|exact IH]. now injection 1 as <-.
Qed.

Lemma matching data hs s global i r : matches data global i r = true ->
  InitialCaps.registered_cap (memory data hs s) (if global then eq GlobalData else fun k => k <> Stack)
    (object_cap i r) /\ InitialCaps.flavour (flag data) (object_cap i r).
Proof.
  destruct i as [b n]. unfold matches. cbn [generation addr]. rewrite andb_true_iff.
  intros [N H]. apply Nat.eqb_eq in N. subst n.
  destruct (row data b) as [[[[[p u] t] bs] ws]|] eqn:F; [|discriminate].
  apply andb_true_iff in H as [Kind Read]. rewrite Bool.eqb_true_iff in Read.
  pose proof (found _ _ _ F) as At.
  split.
  - destruct r; eexists; split; [exact At| |exact At|]; cbn [region_of r_kind];
      destruct global; destruct (Z.testbit t 48); easy.
  - destruct r; unfold InitialCaps.flavour,object_cap,flag; cbn [addr]; now rewrite F.
Qed.

Lemma checked data hs s global p : alias data global p = true ->
  InitialCaps.registered_cap (memory data hs s) (if global then eq GlobalData else fun k => k <> Stack)
    (ptr_cap p) /\ InitialCaps.flavour (flag data) (ptr_cap p).
Proof.
  unfold alias. destruct (ptr_cap p); try (intros; now split).
  - exact (matching data hs s global _ false).
  - exact (matching data hs s global _ true).
Qed.

(** The shadow map only selects a lower word. The loader looks up
    the permission separately, so even an arbitrary word cannot
    create a writable alias for a read-only object. *)
Lemma shadow data hs s a : let m := memory data hs s in
  InitialCaps.ordinary m (m_aux m a) /\ InitialCaps.flavour (flag data) (m_aux m a).
Proof.
  cbn [memory m_aux]. destruct (a mod 8 =? 0); [|now split].
  destruct (M.find _ _) as [b|]; [|now split]. unfold classify. destruct (b =? 0); [now split|].
  fold (row data b). destruct (row data b) as [[[[[p u] t] bs] ws]|] eqn:F.
  - apply (matching data hs s false (id b) (Z.testbit t 49)).
    unfold matches. cbn [id generation addr]. rewrite F,Bool.eqb_reflx. reflexivity.
  - destruct (find (fun '(q,_,_,_) => q =? b) hs) as [[[[q z] t] ws]|]; now split.
Qed.

Lemma initial data hs s ge xs label f v : check data ge xs = true ->
  InitialCaps.initially ge (mkFunctionCall label f xs (memory data hs s) v).
Proof.
  unfold check. rewrite andb_true_iff,!forallb_forall. intros [G X].
  split; [|exists (flag data)]; split; [|split| |split]; cbn [call_memory call_arguments].
  - intros p I. exact (proj1 (checked data hs s true p (G p I))).
  - intro a. exact (proj1 (shadow data hs s a)).
  - intros p I. exact (proj1 (checked data hs s false p (X _ I))).
  - intros p I. exact (proj2 (checked data hs s true p (G p I))).
  - intro a. exact (proj2 (shadow data hs s a)).
  - intros p I. exact (proj2 (checked data hs s false p (X _ I))).
Qed.

Theorem sound data hs s patch ge xs label f v : check data ge xs = true ->
  InitialCaps.initially ge (mkFunctionCall label f xs (logical data hs s patch) v).
Proof.
  destruct patch as [[p ws]|]; [|apply initial]. intro Test. apply initial.
  assert (Eq : forall b, row (map (replace_shadow p ws) data) b = option_map (replace_shadow p ws) (row data b)).
  { clear Test. intro b. unfold row. induction data as [|[[[[q u] t] bs] old] data IH]; [reflexivity|].
    cbn [map find replace_shadow base]. destruct (q =? b); [reflexivity|exact IH]. }
  assert (Same : forall g i r, matches (map (replace_shadow p ws) data) g i r = matches data g i r).
  { intros g i r. unfold matches. rewrite Eq. now destruct (row data (addr i)) as [[[[[q u] t] bs] old]|]. }
  assert (Alias : forall g x, alias (map (replace_shadow p ws) data) g x = alias data g x).
  { intros g x. unfold alias. destruct (ptr_cap x); auto. }
  revert Test. unfold check. rewrite !andb_true_iff,!forallb_forall. intros [G X]. split.
  - intros x I. rewrite Alias. auto.
  - intros x I. specialize (X x I). destruct x; auto. now rewrite Alias.
Qed.

(** The alias check supplies the caller's initial permissions. The
    library still registers its own private roots separately. *)
Theorem entry data hs s patch p extra ge call fr fuel :
  call_memory call = logical data hs s patch -> check data ge (call_arguments call) = true ->
  ColdPermission.exposed ge p -> PrivateHeap.registered extra (call_memory call) ->
  call_frame (call_function call) (call_arguments call) = Some fr ->
  LocatedBindings.state_form (ge_module ge) (mkConfig fr [] (call_memory call) fuel) ->
  ColdPermission.state p extra ge (mkConfig fr [] (call_memory call) fuel).
Proof.
  intros Mem Test Exposed Roots Frame Form.
  refine (ColdPermission.entry p extra ge call fr fuel Exposed _ Roots Frame _ Form).
  - destruct call as [label f xs m v]. cbn [call_memory] in Mem. subst m. now apply sound.
  - rewrite Mem. destruct patch as [[b ws]|]; apply EntryFinite.canonical.
Qed.
