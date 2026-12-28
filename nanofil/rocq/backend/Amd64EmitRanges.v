(** The frame allocator can fail when it cannot find
    an endpoint of a live range. Once liveness succeeds,
    the range scan succeeds for every temporary with a
    storage class. We use both passes over the same list
    of touches to prove this. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi
  Amd64AllocatedFrame Amd64AllocatedTouches Amd64AllocatedPoints Amd64AllocatedCoverage.
From Backend Require CheckGuardProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma touch_endpoints ps bs lin lout n :
  In n (map fst (frame_temps ps bs)) ->
  let ts := touch_log ps bs lin lout in
  exists start stop,
    nm_find n (first_touches false (rev' ts)) = Some start /\
    nm_find n (first_touches true ts) = Some stop.
Proof.
  intro Def. intros ts.
  destruct (definition_touch _ _ _ Def) as (x & Point).
  assert (Seen : touched n x ts) by apply Point.
  assert (Back : touched n x (rev' ts)).
  { destruct Seen as (ns & Here & InGroup).
    exists ns. split; [|exact InGroup]. unfold rev'. now rewrite <- rev_alt, <- in_rev. }
  destruct (touched_lookup false _ _ _ Back) as [lo L].
  destruct (touched_lookup true _ _ _ Seen) as [hi H].
  now exists lo,hi.
Qed.

Lemma collect_total {A B} (f : A -> option B) xs :
  (forall x, In x xs -> exists y, f x = Some y) ->
  exists ys, all_some f xs = Some ys.
Proof.
  induction xs as [|x xs IH]; intro Total; [now exists []|].
  destruct (Total x (or_introl eq_refl)) as [y Step].
  destruct (IH (fun a h => Total a (or_intror h))) as [ys Rest].
  exists (y :: ys). cbn [all_some]. now rewrite Step, Rest.
Qed.

Theorem computed_ranges_total ps bs lin lout :
  temp_liveness bs = Some (lin,lout) ->
  (forall n k, In (n,k) (frame_temps ps bs) -> proof_class k = false) ->
  exists rs, computed_ranges ps bs = Some rs.
Proof.
  intros Live Storage.
  unfold computed_ranges, temp_ranges. rewrite Live.
  match goal with
  | |- context[all_some ?step ?xs] =>
    enough (Built : exists raw, all_some step xs = Some raw)
      by (destruct Built as [raw Done]; rewrite Done; eexists; reflexivity)
  end.
  apply collect_total. intros [n k] Here. apply CheckGuardProof.sort_members in Here.
  destruct (touch_endpoints ps bs lin lout n (in_map fst _ _ Here)) as (s & e & Lo & Hi).
  specialize (Storage n k Here). cbn [fst snd]. fold (touch_log ps bs lin lout).
  rewrite Lo, Hi. destruct k; try discriminate; eexists; reflexivity.
Qed.

(** ## A single pointer slot

    A function can use its pointer parameter many times
    without defining another temporary. The endpoint of
    its range may change with every use, but the choice
    of slot stays the same. *)

Theorem one_pointer_slot ps bs lin lout n :
  temp_liveness bs = Some (lin,lout) ->
  frame_temps ps bs = [(n,P)] ->
  temp_slots ps bs [(n,P)] = Some (mkSlots [(n,(PoolPointer,0))] 0 1 0).
Proof.
  intros Live Temps.
  assert (Member : In n (map fst (frame_temps ps bs))) by (rewrite Temps; now left).
  destruct (touch_endpoints _ _ lin lout _ Member) as (s & e & Lo & Hi).
  unfold temp_slots, temp_ranges. rewrite Live. cbn [all_some fst snd].
  fold (touch_log ps bs lin lout). rewrite Lo, Hi. reflexivity.
Qed.

(** ## A block that returns

    A block with no successor reads the same live-out set
    in every round. The first round computes its live-in
    set. A second round, if necessary, observes no change. *)

Local Lemma names_same ns : names_eqb ns ns = true.
Proof.
  induction ns as [|n ns IH]; [reflexivity|].
  cbn [names_eqb]. now rewrite term_eqb_refl, IH.
Qed.

Local Lemma live_early k step m :
  snd (live_rounds 1 step m) = false ->
  snd (live_rounds (S k) step m) = false.
Proof.
  induction k as [|k IH]; intro Fixed; [exact Fixed|].
  specialize (IH Fixed). remember (S k) as j.
  cbn [live_rounds]. now rewrite IH.
Qed.

Lemma returning_rounds k l succs gk eu m :
  nm_find l succs = Some [] ->
  snd (live_rounds (S k) (live_round [l] succs gk eu) m) = false.
Proof.
  intro Exit. apply live_early. cbn [live_rounds].
  unfold live_round. cbn [fold_left fst snd]. rewrite Exit.
  destruct (nm_find l gk) as [[gen kill]|]; [|reflexivity].
  cbn [live_out fold_left].
  destruct (names_eqb _ _) eqn:Same; [reflexivity|].
  cbn [fst snd]. unfold names_at. rewrite nm_find_add, term_eqb_refl, names_same. reflexivity.
Qed.

Theorem returning_liveness l phis ins j :
  Cfg.jump_succs j = [] ->
  exists lin lout, temp_liveness [mkFBlock l phis ins j] = Some (lin,lout).
Proof.
  intro Exit.
  assert (Graph : Cfg.func_cfg [mkBlock l [] [] j] =
    Some (Cfg.mkCfg l [l] (nm_of_list [(l,[])]) (nm_of_list [(l,[])]))).
  { unfold Cfg.func_cfg.
    cbn [map b_label b_jump flat_map]. rewrite Exit.
    cbn [map app forallb negb List.length Cfg.reverse_postorder fold_left].
    unfold nm_mem. rewrite nm_find_empty.

    unfold nm_of_list. cbn [fold_left fst snd]. rewrite nm_find_add, term_eqb_refl. reflexivity. }
  unfold temp_liveness.
  cbn [map fb_label fb_jump]. rewrite Graph.
  cbn [Cfg.cfg_rpo Cfg.cfg_succs filter map].
  assert (Member : nm_mem l (nm_of_list [(l,tt)]) = true).
  { unfold nm_mem, nm_of_list. cbn [fold_left fst snd].
    now rewrite nm_find_add, term_eqb_refl. }
  rewrite Member. change (rev' [l]) with [l]. cbn [negb app].
  rewrite returning_rounds.
  - eexists; eexists. reflexivity.
  - unfold nm_of_list. cbn [fold_left fst snd]. now rewrite nm_find_add, term_eqb_refl.
Qed.
