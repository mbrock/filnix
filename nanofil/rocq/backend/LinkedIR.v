(** A call to another file returns only if the linked function runs to a
    normal return. We count nested crossings between files, not steps
    inside a file. A finite execution can cross the same edge repeatedly. *)
From Stdlib Require Import List Relations ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Steps
  Identity Validate ExternalCalls ExternalMachine.
From Backend Require Import OpenIR Amd64Word.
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

(** A fast call can share a tag across integer widths. A caller that
    requests a 32-bit integer observes only the low half of the result. *)
Definition observed r body := match r,body with
  | CResult _ W, Ret (WInt x) => Ret (WInt (wrap S32 x))
  | _, _ => body end.

(** A data return already supplies a packet of pointers. For other
    normal returns the caller uses the conversion saved at entry.
    A trap ends the run in the callee and cannot resume the caller. *)
Definition delivery r (words : option (list class * list class)) raw :=
  match raw with
  | RetData _ => deliver r raw
  | Ret _ | RetVoid | Rets _ =>
      match words with
      | Some (cw,kw) => converted_outcome cw kw raw
      | None => Some (observed r raw)
      end
  | _ => None
  end.

(** The callee binds its fixed parameters from converted words. Its
    variadic [[snapshot]] keeps the original packet, including any extra
    arguments. Both views follow the same rule as an in-file call. *)
Definition crossing E dst f s xs m o t := exists ys words fr fuel ir raw,
  indirect_call_conv f (site_result s) (site_args s) xs = Some (Converted ys words) /\
  packet_frame f (ys,xs) = Some fr /\ fuel < 0 /\
  open_reachable E dst (mkConfig fr [] m fuel) ir /\ c_callers ir = [] /\ final dst ir raw /\
  invalidate_locals (fr_locals (c_frame ir)) (c_mem ir) = Some t /\
  delivery (site_result s) words raw = Some o.

(** Every crossing uses the same private [[root|roots]]. Only a call
    that leaves the linked image draws directly on this authority. *)
Definition extend_roots extra (L : links) (E : OpenIR.effect) : OpenIR.effect := fun ge s xs m o t =>
  match L ge (site_name s) with
  | None => E_roots extra ge s xs m o t
  | Some (dst,f) => fn_name f = site_name s /\ find_fn dst (site_name s) = Some (Defined f) /\
      crossing E dst f s xs m o t
  end.

Section Roots.
Variable extra : list Values.ptr.
Fixpoint E_n_roots (L : links) (n : nat) : OpenIR.effect :=
  match n with
  | O => fun ge s xs m o t => L ge (site_name s) = None /\ E_roots extra ge s xs m o t
  | S k => extend_roots extra L (E_n_roots L k)
  end.
End Roots.
Definition E_link_roots extra L : OpenIR.effect := fun ge s xs m o t => exists n, E_n_roots extra L n ge s xs m o t.

Definition extend := extend_roots [].
Definition E_n := E_n_roots [].
Definition E_link := E_link_roots [].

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

Lemma lift_crossing E F : includes E F -> forall dst f s xs m o t,
  crossing E dst f s xs m o t -> crossing F dst f s xs m o t.
Proof.
  intros Sub dst f s xs m o t (ys & words & fr & fuel & ir & raw & Conv & Frame & Neg & Path & Post).
  exists ys,words,fr,fuel,ir,raw. split; [exact Conv|]. split; [exact Frame|]. split; [exact Neg|].
  split; [exact (lift_path _ _ Sub _ _ _ Path)|exact Post].
Qed.

Section PrivateRoots.
Variable extra : list Values.ptr.
Lemma deeper_roots L n k : (n <= k)%nat -> includes (E_n_roots extra L n) (E_n_roots extra L k).
Proof.
  assert (Next : forall j, includes (E_n_roots extra L j) (E_n_roots extra L (S j))).
  { intro j. induction j; intros ge s xs m o t Run.
    - destruct Run as [No Leaf]. cbn [E_n_roots]. unfold extend_roots. now rewrite No.
    - change (extend_roots extra L (E_n_roots extra L j) ge s xs m o t) in Run.
      change (extend_roots extra L (E_n_roots extra L (S j)) ge s xs m o t). unfold extend_roots in *.
      destruct (L ge (site_name s)) as [[dst f]|]; auto.
      destruct Run as (N & F & R). split; [assumption|]. split; [assumption|]. eapply lift_crossing; eassumption. }
  intro H. induction H; [intros ge s xs m o t R; exact R|].
  intros ge s xs mem0 o t R. apply Next. now apply IHle.
Qed.

Lemma finite_depth_roots L dst c d : open_reachable (E_link_roots extra L) dst c d -> exists n, open_reachable (E_n_roots extra L n) dst c d.
Proof.
  intro Path. induction Path.
  - destruct H as [c d Step|c s xs o t e Site Args [n R] Bind].
    + exists O. now apply rt_step,open_core.
    + exists n. apply rt_step. eapply open_return; eassumption.
  - exists O. apply rt_refl.
  - destruct IHPath1 as [n A], IHPath2 as [k B]. exists (Nat.max n k). eapply rt_trans.
    + exact (lift_path _ _ (deeper_roots L _ _ (Nat.le_max_l n k)) _ _ _ A).
    + exact (lift_path _ _ (deeper_roots L _ _ (Nat.le_max_r n k)) _ _ _ B).
Qed.

Theorem compiled_return_roots L ge s xs m o t dst f :
  L ge (site_name s) = Some (dst,f) -> fn_name f = site_name s ->
  find_fn dst (site_name s) = Some (Defined f) ->
  crossing (E_link_roots extra L) dst f s xs m o t -> E_link_roots extra L ge s xs m o t.
Proof.
  intros Link N F (ys & words & fr & fuel & ir & raw & Conv & Frame & Neg & Path & Post).
  destruct (finite_depth_roots _ _ _ _ Path) as [n Run]. exists (S n). cbn [E_n_roots]. unfold extend_roots. rewrite Link.
  split; [assumption|]. split; [assumption|]. exists ys,words,fr,fuel,ir,raw. auto 6.
Qed.

End PrivateRoots.
Lemma deeper L n k : (n <= k)%nat -> includes (E_n L n) (E_n L k).
Proof. exact (deeper_roots [] L n k). Qed.

Lemma finite_depth L dst c d : open_reachable (E_link L) dst c d -> exists n, open_reachable (E_n L n) dst c d.
Proof. exact (finite_depth_roots [] L dst c d). Qed.

Theorem compiled_return L ge s xs m o t dst f :
  L ge (site_name s) = Some (dst,f) -> fn_name f = site_name s ->
  find_fn dst (site_name s) = Some (Defined f) ->
  crossing (E_link L) dst f s xs m o t -> E_link L ge s xs m o t.
Proof. exact (compiled_return_roots [] L ge s xs m o t dst f). Qed.

Theorem caller_step L ge c s xs o t e dst f :
  open_site ge c s -> map_option (arg_x ge (fr_env (c_frame c))) (site_args s) = Some xs ->
  L ge (site_name s) = Some (dst,f) -> fn_name f = site_name s ->
  find_fn dst (site_name s) = Some (Defined f) ->
  crossing (E_link L) dst f s xs (c_mem c) o t ->
  returned_env (site_result s) o (fr_env (c_frame c)) = Some e ->
  open_step (E_link L) ge c (resume_external c s e t).
Proof. intros. eapply open_return; [eassumption|eassumption|eapply compiled_return; eassumption|eassumption]. Qed.

Lemma library_rows_roots extra ge s xs m o t : E_roots extra ge s xs m o t -> rows m t /\ persists m t.
Proof.
  intros (born & u & src & wr & rel & ys & G & _ & _ & Local & _).
  assert (Grow : persists m u /\ rows m u).
  { clear -G. induction G as [m|m al size b bs u q Size Fresh End G [P [Old New]]].
    - split; [apply persists_refl|]. unfold rows. intuition congruence.
    - split; [eapply persists_trans; [apply allocated_persists|exact P]|]. split.
      { intros d r At Block. apply Old; [|assumption]. rewrite (lookup_old _ _ _ _ _ At).
        unfold retire,victim. destruct (req_kind q),(r_kind r),(r_life r); intuition congruence. }
      intros d r NoneD At.
      destruct (oid_eqb (new_id m b) d) eqn:E.
      + apply oid_eqb_eq in E. subst d. specialize (P (new_id m b) (mkRegion (new_id m b) (b + req_extent q) Heap Live) ltac:(cbn [allocated m_regions object_region r_id]; now rewrite oid_eqb_refl)).
        rewrite At in P. destruct P as [H|H]; injection H as ->; now left.
      + apply New; [cbn [allocated m_regions object_region r_id]; now rewrite E, lookup_retire, NoneD|assumption]. }
  destruct Grow as [P [Old New]]. pose proof Local as (Ids & Regions & _).
  split; [|exact (persists_trans _ _ _ P (kept_ids_persists _ _ (local_effect_kept _ _ _ _ _ _ Local) Ids))].
  split.
  - intros b r At Block. specialize (Old b r At Block). destruct (Ids _ _ Old) as [z Z].
    destruct (Regions _ _ Z) as (y & Y & [->|(_ & Kind & Life & _)]); destruct Block; congruence.
  - intros b r Absent At. destruct (Regions _ _ At) as (y & Y & [->|(_ & _ & _ & ->)]); auto.
Qed.

Lemma library_rows ge s xs m o t : E_safe ge s xs m o t -> rows m t /\ persists m t.
Proof. exact (library_rows_roots [] ge s xs m o t). Qed.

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
