(** A call to another file returns only if the linked function runs to a
    normal return. We count nested crossings between files, not steps
    inside a file. A finite execution can cross the same edge repeatedly. *)
From Stdlib Require Import List Relations ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Steps
  Identity Validate ExternalCalls ExternalMachine.
From Backend Require Import OpenIR.
From Backend Require LocatedMemory.
Import ListNotations.
Local Open Scope Z_scope.

Definition links := genv -> name -> option (genv * func).

(** A data return supplies as many pointer words as the caller requests.
    A short packet traps in [return_step] and cannot resume the caller. *)
Definition deliver (r : call_result) (raw : outcome) : option outcome :=
  match raw with
  | Ret _ | Rets _ | RetVoid => Some raw
  | RetData xs =>
      let ks := result_words r in
      if (length xs <? length ks)%nat then None else
      let* ys := map2_option (fun k x => generic_word P k x) ks (firstn (length ks) xs) in
      Some (words_outcome ys)
  | _ => None end.

Definition runs (E : OpenIR.effect) dst f xs m r o t := exists fr fuel ir raw,
  call_frame f xs = Some fr /\ fuel < 0 /\
  open_reachable E dst (mkConfig fr [] m fuel) ir /\ c_callers ir = [] /\ final dst ir raw /\
  invalidate_locals (fr_locals (c_frame ir)) (c_mem ir) = Some t /\ deliver r raw = Some o.

Definition extend (L : links) (E : OpenIR.effect) : OpenIR.effect := fun ge s xs m o t =>
  match L ge (site_name s) with
  | None => E_safe ge s xs m o t
  | Some (dst,f) => fn_name f = site_name s /\ find_fn dst (site_name s) = Some (Defined f) /\
      runs E dst f xs m (site_result s) o t
  end.

Fixpoint E_n (L : links) (n : nat) : OpenIR.effect :=
  match n with
  | O => fun ge s xs m o t => L ge (site_name s) = None /\ E_safe ge s xs m o t
  | S k => extend L (E_n L k)
  end.
Definition E_link L : OpenIR.effect := fun ge s xs m o t => exists n, E_n L n ge s xs m o t.

(** The caller retains each object identity, even when the call frees
    its storage. Its own stack objects keep their bounds. A caller with
    hidden locals will also need protection for their bytes and shadow
    slots, as in [SelectLocalFrame.import_other]. *)
Definition rows m t :=
  (forall b r, object_region b (m_regions m) = Some r -> r_kind r <> Heap \/ r_life r = Freed ->
    object_region b (m_regions t) = Some r) /\
  (forall b r, object_region b (m_regions m) = None -> object_region b (m_regions t) = Some r ->
    r_kind r = Heap \/ r = mkRegion b (addr b) Stack Freed).

Record boundary s m o t : Prop := {
  bytes_ok : LocatedMemory.canonical_memory t;
  packet_ok : exists ys, result_packet (site_result s) o ys;
  region_bounds : regions_ok t;
  identities : persists m t;
  lifetimes : rows m t
}.

Definition includes (E F : OpenIR.effect) := forall ge s xs m o t, E ge s xs m o t -> F ge s xs m o t.

Lemma lift_path E F : includes E F -> forall ge c d, open_reachable E ge c d -> open_reachable F ge c d.
Proof.
  intros Sub ge c d Path. induction Path; [|apply rt_refl|eapply rt_trans; eassumption].
  apply rt_step. destruct H; [now apply open_core|eapply open_return; eauto].
Qed.

Lemma lift_runs E F : includes E F -> forall dst f xs m r o t, runs E dst f xs m r o t -> runs F dst f xs m r o t.
Proof.
  intros Sub dst f xs m r o t (fr & fuel & ir & raw & Frame & Neg & Path & Post).
  exists fr,fuel,ir,raw. split; [assumption|]. split; [assumption|]. split; [eapply lift_path; eassumption|exact Post].
Qed.

Lemma deeper L n k : (n <= k)%nat -> includes (E_n L n) (E_n L k).
Proof.
  assert (Next : forall j, includes (E_n L j) (E_n L (S j))).
  { intro j. induction j; intros ge s xs m o t Run.
    - destruct Run as [No Leaf]. cbn [E_n]. unfold extend. now rewrite No.
    - change (extend L (E_n L j) ge s xs m o t) in Run.
      change (extend L (E_n L (S j)) ge s xs m o t). unfold extend in *.
      destruct (L ge (site_name s)) as [[dst f]|]; auto.
      destruct Run as (N & F & R). split; [assumption|]. split; [assumption|]. eapply lift_runs; eassumption. }
  intro H. induction H; [intros ge s xs m o t R; exact R|].
  intros ge s xs mem0 o t R. apply Next. now apply IHle.
Qed.

Lemma finite_depth L dst c d : open_reachable (E_link L) dst c d -> exists n, open_reachable (E_n L n) dst c d.
Proof.
  intro Path. induction Path.
  - destruct H as [c d Step|c s xs o t e Site Args [n R] Bind].
    + exists O. now apply rt_step,open_core.
    + exists n. apply rt_step. eapply open_return; eassumption.
  - exists O. apply rt_refl.
  - destruct IHPath1 as [n A], IHPath2 as [k B]. exists (Nat.max n k). eapply rt_trans.
    + exact (lift_path _ _ (deeper L _ _ (Nat.le_max_l n k)) _ _ _ A).
    + exact (lift_path _ _ (deeper L _ _ (Nat.le_max_r n k)) _ _ _ B).
Qed.

Theorem compiled_return L ge s xs m o t dst f :
  L ge (site_name s) = Some (dst,f) -> fn_name f = site_name s ->
  find_fn dst (site_name s) = Some (Defined f) ->
  runs (E_link L) dst f xs m (site_result s) o t -> E_link L ge s xs m o t.
Proof.
  intros Link N F (fr & fuel & ir & raw & Frame & Neg & Path & Post).
  destruct (finite_depth _ _ _ _ Path) as [n Run]. exists (S n). cbn [E_n]. unfold extend. rewrite Link.
  split; [assumption|]. split; [assumption|]. exists fr,fuel,ir,raw. auto.
Qed.

Theorem caller_step L ge c s xs o t e dst f :
  open_site ge c s -> map_option (arg_x ge (fr_env (c_frame c))) (site_args s) = Some xs ->
  L ge (site_name s) = Some (dst,f) -> fn_name f = site_name s ->
  find_fn dst (site_name s) = Some (Defined f) ->
  runs (E_link L) dst f xs (c_mem c) (site_result s) o t ->
  returned_env (site_result s) o (fr_env (c_frame c)) = Some e ->
  open_step (E_link L) ge c (resume_external c s e t).
Proof. intros. eapply open_return; [eassumption|eassumption|eapply compiled_return; eassumption|eassumption]. Qed.

Lemma library_rows ge s xs m o t : E_safe ge s xs m o t -> rows m t /\ persists m t.
Proof.
  intros (born & u & src & wr & rel & ys & G & _ & _ & Local & _).
  assert (Grow : persists m u /\ rows m u /\ forall b r, object_region b (m_regions m) = Some r ->
    object_region b (m_regions u) = Some r).
  { clear -G. induction G as [m|m al size b bs u q Size Fresh End G [P [[Old New] Keep]]].
    - split; [apply persists_refl|]. unfold rows. intuition congruence.
    - destruct Fresh as (_ & _ & _ & Free & _).
      pose proof (allocated_persists m q b Free) as A.
      assert (Same : forall d r, object_region d (m_regions m) = Some r ->
        object_region d (m_regions u) = Some r).
      { intros d r At. apply Keep. cbn [allocated m_regions object_region r_id]. destruct (oid_eqb (new_id m b) d) eqn:E; [apply oid_eqb_eq in E; pose proof (unused_id m b Free); congruence|exact At]. }
      split; [eapply persists_trans; eassumption|]. split; [|exact Same].
      split; [intros d r H _; auto|]. intros d r NoneD At.
      destruct (oid_eqb (new_id m b) d) eqn:E.
      + apply oid_eqb_eq in E. subst d. specialize (Keep (new_id m b) (mkRegion (new_id m b) (b + req_extent q) Heap Live) ltac:(cbn [allocated m_regions object_region r_id]; now rewrite oid_eqb_refl)).
        rewrite At in Keep. injection Keep as ->. now left.
      + apply New; [cbn [allocated m_regions object_region r_id]; now rewrite E|assumption]. }
  destruct Grow as [P [[Old New] Keep]]. pose proof Local as (Ids & Regions & _).
  split; [|exact (persists_trans _ _ _ P (kept_ids_persists _ _ (local_effect_kept _ _ _ _ _ _ Local) Ids))].
  split.
  - intros b r At Block. specialize (Keep b r At). destruct (Ids _ _ Keep) as [z Z].
    destruct (Regions _ _ Z) as (y & Y & [->|(_ & Kind & Life & _)]); destruct Block; congruence.
  - intros b r Absent At. destruct (Regions _ _ At) as (y & Y & [->|(_ & _ & _ & ->)]); auto.
Qed.

Theorem E_safe_boundary ge s xs m o t : E_safe ge s xs m o t -> regions_ok m -> boundary s m o t.
Proof.
  intros Effect Ok. destruct (E_safe_memory _ _ _ _ _ _ Effect Ok) as (B & R & P & _).
  constructor; auto; [|exact (proj1 (library_rows _ _ _ _ _ _ Effect))].
  destruct Effect as (? & ? & ? & ? & ? & ys & _ & _ & _ & _ & _ & Result & _). now exists ys.
Qed.

(** Selection remembers only what the next instruction needs about a
    past return. The step that witnesses the return must also satisfy
    the relation that the caller chose. *)
Definition E_boundary : OpenIR.effect := fun _ s _ m o t => boundary s m o t.

Definition accepted (E : OpenIR.effect) : OpenIR.effect := fun ge s xs m o t =>
  E ge s xs m o t /\ (regions_ok m -> boundary s m o t).

Lemma accept_library ge s xs m o t : E_safe ge s xs m o t -> accepted E_safe ge s xs m o t.
Proof. intro H. exact (conj H (E_safe_boundary _ _ _ _ _ _ H)). Qed.
