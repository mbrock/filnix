(** A variadic function needs a copy of its arguments so that it can
    read them later. The IR first binds the named parameters and then
    makes the copy. We choose one register layout for both steps. *)

From Stdlib Require Import List ZArith Relations Lia.
From Backend Require SelectLocalStart.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Single Evidence Identity.
From Backend Require Import Located SelectDriver SelectRep SelectCall SelectInv.
From Backend Require LocatedReplay SelectRuntime OpenReplay OpenLocated OpenIR BufferedBase.
From Backend Require Import SelectVariadicStep.
Import ListNotations.
Local Open Scope Z_scope.
Lemma unchanged w md ge c l next : program_ok md ge -> BufferedBase.ready w md c ->
  LocatedReplay.replay md ge c l -> lstep ge (layout_of md) l next ->
  lc_mem l = lc_mem next -> LocatedReplay.replay md ge c next.
Proof.
  intros (V & P & R & Env) Ready Old Step Same.
  eapply OpenReplay.open_replay_member; [exact V|exact P|exact R|exact Env|exact (BufferedBase.member _ _ _ Ready)|exact Old|
    now apply OpenLocated.located_core|apply persists_same; now rewrite Same|rewrite <- Same;exact (proj1 Old)|rewrite <- Same;exact (proj1 (proj2 Old))].
Qed.
(** Both kinds of call reach the same snapshot instruction. At this
    point the fixed parameters already have their final values. *)
Lemma copy_packet w md c ge suspended m fuel g xs first init base fixed :
  let lo := layout_of md in let pm := lo_place lo g in let ptr := hidden m xs base in
  let mid := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Snapshot xs (b_label first))) suspended m fuel in
  let dst := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) suspended (promoted m xs base) fuel in
  program_ok md ge -> BufferedBase.ready w md c -> LocatedReplay.replay md ge c mid ->
  (xs <> [] -> base + req_extent (packet_request xs) <= 2^48) ->
  loaded pm (put va_snapshot ptr fixed) init ->
  forallb snapshot_word xs = true -> (xs <> [] -> fresh m (packet_request xs) base) ->
  lstep ge lo mid dst /\ LocatedReplay.replay md ge c dst.
Proof.
  intros lo pm ptr mid dst Program Ready Old End Load Words Fresh.
  enough (Step : lstep ge lo mid dst).
  { split; [exact Step|].
    destruct xs as [|x xs]; [exact (unchanged _ _ _ _ _ _ Program Ready Old Step eq_refl)|].
    destruct Program as (Valid & Plain & Reads & Env).
    assert (Size : 0 <= req_extent (packet_request (x::xs))).
    { cbn [packet_request heap_req req_extent]. apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia. }
    specialize (End ltac:(discriminate)).
    destruct (OpenIR.grant_bounds m _ base (conj (proj1 Old) (proj1 (proj2 Old)))
      (Fresh ltac:(discriminate)) ltac:(lia) End) as [Fit Empty].
    assert (Regions : m_regions (lc_mem dst) = m_regions (allocated m (packet_request (x::xs)) base))
      by apply snapshot_values_regions.
    eapply OpenReplay.open_replay_member; [exact Valid|exact Plain|exact Reads|exact Env|exact (BufferedBase.member _ _ _ Ready)|exact Old|
      now apply OpenLocated.located_core| |now rewrite Regions|now rewrite Regions].
    exact (persists_trans _ _ _ (allocated_persists _ _ _) (persists_same _ _ Regions)). }
  unfold mid,dst. set (e := view pm init).
  set (next := fun v mem => mkConfig (Semantics.mkFrame g (put va_snapshot v e) (SelectLocalStart.pending g) None (Enter (b_label first) None))
    (callers_of lo suspended) mem fuel).
  eapply lstep_local with (s0:=init) (s1:=init) (s2:=init) (c':=next ptr (promoted m xs base));
    [apply loses_same| |reflexivity|apply loses_same| |apply loses_same].
  - destruct xs as [|x xs]; [apply step_next; reflexivity|].
    eapply step_fresh with (q:=packet_request (x::xs)) (base:=base)
      (k:=fun a => next (hidden m (x::xs) a) (promoted m (x::xs) a)); [|apply Fresh; discriminate].
    cbn -[forallb snapshot_values allocated put view callers_of heap_req]. now rewrite Words.
  - change (writes pm [va_snapshot] e (put va_snapshot ptr e) init init).
    split; [|reflexivity]. intros n k Temp Changed.
    destruct (name_eqb n va_snapshot) eqn:E.
    + apply term_eqb_eq in E. subst n. rewrite Evidence.lookup_put_same.
      apply Load; [exact Temp|apply Evidence.lookup_put_same].
    + assert (N : n <> va_snapshot) by (intro Eq; subst n; discriminate).
      rewrite Single.lookup_put_ne in Changed by exact N. destruct Changed as [[Bad|[]]|Bad]; congruence.
Qed.

Lemma receipt w md c ge f st locals b rest j cs m fuel res name args g xs first bs init base :
  let lo := layout_of md in
  let pm := lo_place lo g in let ptr := hidden m xs base in
  let fixed := bindings g (firstn (length (fn_params g)) xs) in
  let saved := mkLFrame f st locals None (Exec b rest j) in
  let suspended := (saved,mkPending res None)::cs in
  let l := mkLConfig (mkLFrame f st locals None (Exec b (Call res (Global name) args :: rest) j)) cs m fuel in
  let dst := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) suspended (promoted m xs base) fuel in
  program_ok md ge -> BufferedBase.ready w md c -> LocatedReplay.replay md ge c l ->
  (xs <> [] -> base + req_extent (packet_request xs) <= 2^48) ->
  map_option (arg_x ge (view (lo_place lo f) st)) args = Some xs ->
  find_fn ge name = Some (Defined g) -> (length (fn_params g) <= length xs)%nat ->
  fn_blocks g = first::bs -> variadic_func g = true ->
  lookup va_snapshot fixed = None -> loaded pm (put va_snapshot ptr fixed) init ->
  forallb snapshot_word xs = true -> (xs <> [] -> fresh m (packet_request xs) base) ->
  lreachable ge lo l dst /\ LocatedReplay.replay md ge c dst.
Proof.
  intros lo pm ptr fixed saved suspended l dst Program Ready Replay End Args Find Enough Blocks Var Absent Load Words Fresh.
  set (fr := Semantics.mkFrame g fixed (SelectLocalStart.pending g) None (Snapshot xs (b_label first))).
  assert (Frame : call_frame g xs = Some fr).
  { unfold call_frame. apply Nat.ltb_ge in Enough. now rewrite Enough,Blocks,Var. }
  assert (Bound : loaded pm fixed init).
  { intros n k x Temp Read. apply (Load n k x Temp). rewrite Single.lookup_put_ne; [exact Read|congruence]. }
  set (mid := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Snapshot xs (b_label first))) suspended m fuel).
  assert (CallStep : lstep ge lo l mid) by exact (SelectCall.suspend ge lo f st locals b rest j cs m fuel res name args g xs fr init Args Find Frame Bound).
  pose proof (unchanged _ _ _ _ _ _ Program Ready Replay CallStep eq_refl) as Old.
  destruct (copy_packet w md c ge suspended m fuel g xs first init base fixed Program Ready Old End Load Words Fresh)
    as [Step Path]. split; [eapply rt_trans; [apply rt_step; exact CallStep|apply rt_step; exact Step]|exact Path].
Qed.
