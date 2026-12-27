(** A [[validator]] can spend much of its time looking for earlier
    checks that justify a later access. The search repeatedly asks
    whether a [[temporary]] has exactly one definition. The faster
    validator builds a [[name-map|name map]] of those definitions
    once per function and uses it to answer these questions.

    A [[check_ahead|scheduled check]] can cover bytes that only a
    later instruction will access. To justify this, the validator
    normally walks the function backward. A function without scheduled
    checks needs no such walk. We prove that both shortcuts preserve
    all four tables that the [[evidence-pass|evidence pass]] reads. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Maps Syntax Cfg Validate.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Functions without scheduled checks

    The backward pass collects the names of the checks it justifies.
    If no instruction can add a name, the final list stays empty
    regardless of the path through the function. *)

(** Only a scheduled check can add a proof name to the list. *)
Definition scheduled_check (i : inst) : bool :=
  match i with Let _ A (CheckAhead _ _ _ _ _) _ => true | _ => false end.

Local Lemma no_scheduled_accept once next i :
  scheduled_check i = false -> ahead_accepts once next i = None.
Proof.
  destruct i as [q k o args| | | | | | | | | |]; try reflexivity.
  destruct k; try reflexivity. destruct o; try reflexivity. discriminate.
Qed.

(** The backward walk through one block preserves the incoming list
    when the block has no scheduled check. *)
Local Lemma no_scheduled_insts once ptrs ris after next js :
  existsb scheduled_check ris = false ->
  snd (ahead_insts once ptrs ris after next js) = js.
Proof.
  revert after next js. induction ris as [|i rest IH]; intros after next js H.
  - reflexivity.
  - cbn [existsb] in H. apply orb_false_iff in H as [Hi Hrest].
    cbn [ahead_insts]. rewrite (no_scheduled_accept once next i Hi). now apply IH.
Qed.

(** The pass processes blocks and instructions in reverse order.
    Reversing a list cannot introduce a scheduled check. *)
Local Lemma rev_absent {A : Type} (p : A -> bool) xs :
  existsb p xs = false -> existsb p (rev xs) = false.
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. cbn [existsb rev].
  rewrite existsb_app. intros H. apply orb_false_iff in H as [Hx Hxs].
  cbn [existsb]. now rewrite Hx, (IH Hxs).
Qed.

(** Each block preserves the list, even though its entry needs
    can still affect the analysis of earlier blocks. *)
Local Lemma no_scheduled_blocks order once ptrs bs ins js :
  existsb (fun b => existsb scheduled_check (b_insts b)) bs = false ->
  snd (fold_left (ahead_block order once ptrs) bs (ins, js)) = js.
Proof.
  revert ins js. induction bs as [|b rest IH]; intros ins js H; [reflexivity|].
  cbn [existsb] in H. apply orb_false_iff in H as [Hb Hrest].
  cbn [fold_left ahead_block].
  match goal with
  | |- context [ahead_insts _ _ _ ?out _ _] =>
    pose proof (no_scheduled_insts once ptrs _ out [] js (rev_absent _ _ Hb)) as E;
    destruct (ahead_insts once ptrs (rev (b_insts b)) out [] js) as [entry names]
  end.
  cbn [snd] in E. subst names. now apply IH.
Qed.

(** The faster validator runs the original backward pass whenever
    the function contains a scheduled check. *)
Definition scheduled_proofs (f : func) (once : list (name * def)) : list name :=
  if existsb (fun b => existsb scheduled_check (b_insts b)) (fn_blocks f)
  then ahead_justified f once else [].

Lemma scheduled_proofs_eq f once :
  scheduled_proofs f once = ahead_justified f once.
Proof.
  unfold scheduled_proofs. destruct (existsb _ _) eqn:E; [reflexivity|].
  unfold ahead_justified, ahead_fold. symmetry. apply no_scheduled_blocks, rev_absent, E.
Qed.

(** ## Sources of reusable checks

    A [[renew-source|renewal source]] records the check and pointer
    from which a later access may derive its bounds. A [[getter]]
    loads a global address. Both searches need to know which names
    have just one definition, so they share the same index. *)

Section Sources.
Variable once : list (name * def).
Variable known : name -> bool.
Hypothesis known_eq : forall n, known n = once_has once n.

(** The indexed search tests the same two names as the list search. *)
Local Lemma indexed_renew_source_eq i :
  renew_source_by known i = renew_source once i.
Proof.
  destruct i as [q k o args| | | | | | | | | |]; try reflexivity.
  destruct k; try reflexivity. unfold renew_source_by, renew_source.
  match goal with
  | |- context [match ?src with Some _ => _ | None => _ end] =>
    destruct src as [[[[p lo] hi] al]|]
  end; [now rewrite !known_eq|reflexivity].
Qed.

(** Changing the membership test preserves the order of the getters. *)
Local Lemma indexed_getters_eq md f doms :
  repeated_getters_by md f doms known = repeated_getters md f doms once.
Proof.
  unfold repeated_getters_by, repeated_getters. apply flat_map_ext.
  intros [[[l i] d] g]. now rewrite known_eq.
Qed.

(** The [[validator]] keeps the list of single definitions in its original
    order for the later walk through the instructions. It also uses the
    index to collect renewal sources and [[repeated-getter|repeated getters]]. *)
Definition collect_sources (md : module) (f : func) (doms : nmap (Z * Z)) : src :=
  mkSrc (flat_map (fun b => flat_map (fun i => match renew_source_by known i with
                                               | Some r => [r]
                                               | None => []
                                               end) (b_insts b)) (fn_blocks f))
        once (scheduled_proofs f once) (repeated_getters_by md f doms known).

(** Each table agrees with the original search whenever the index
    recognizes exactly the names on the list. *)
Theorem collect_sources_eq md f doms :
  collect_sources md f doms =
  mkSrc (flat_map (fun b => flat_map (fun i => match renew_source once i with
                                               | Some r => [r]
                                               | None => []
                                               end) (b_insts b)) (fn_blocks f))
        once (ahead_justified f once) (repeated_getters md f doms once).
Proof.
  unfold collect_sources. rewrite scheduled_proofs_eq, indexed_getters_eq. f_equal.
  apply flat_map_ext. intros b. apply flat_map_ext. intros i.
  now rewrite indexed_renew_source_eq.
Qed.
End Sources.
