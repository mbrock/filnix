(** A variadic function needs a copy of its arguments so that it can
    read them later. The IR first binds the named parameters and then
    makes the copy. We choose one register layout for both steps. *)

From Stdlib Require Import List ZArith Relations Lia.
From Backend Require SelectLocalStart.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Single Evidence Identity.
From Backend Require Import Located SelectDriver SelectRep SelectCall SelectInv.
From Backend Require LocatedReplay SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

Definition packet_request (xs : list word) := heap_req 16 (8 * Z.of_nat (length xs)).
Definition promoted m xs base := match xs with
  | [] => m
  | _ => snapshot_values xs base (allocated m (packet_request xs) base) end.
Definition hidden m (xs : list word) base := match xs with
  | [] => WPtr (mkPtr 0 CNone)
  | _ => WPtr (mkPtr base (Ro (new_id m base))) end.

(** Both kinds of call reach the same snapshot instruction. At this
    point the fixed parameters already have their final values. *)
Lemma copy_packet w md c ge suspended m fuel g xs first init base fixed :
  let lo := layout_of md in let pm := lo_place lo g in let ptr := hidden m xs base in
  let mid := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Snapshot xs (b_label first))) suspended m fuel in
  let dst := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) suspended (promoted m xs base) fuel in
  program_ok md ge -> SelectRuntime.ready w md c -> LocatedReplay.replay md ge c mid ->
  (xs <> [] -> base + req_extent (packet_request xs) <= 2^48) ->
  loaded pm (put va_snapshot ptr fixed) init ->
  forallb snapshot_word xs = true -> (xs <> [] -> fresh m (packet_request xs) base) ->
  lstep ge lo mid dst /\ LocatedReplay.replay md ge c dst.
Proof.
  intros lo pm ptr mid dst Program Ready Old End Load Words Fresh.
  enough (Step : lstep ge lo mid dst).
  { split; [exact Step|].
    destruct xs as [|x xs]; [exact (replay_one _ _ _ _ _ _ Program Ready Old Step eq_refl)|].
    destruct Program as (Valid & Plain & Reads & Env).
    assert (Size : 0 <= req_extent (packet_request (x::xs))).
    { cbn [packet_request heap_req req_extent]. apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia. }
    exact (proj1 (LocatedReplay.replay_grant _ _ _ _ _ _ _ _ Valid Plain Reads Env Ready Old Step
      (Fresh ltac:(discriminate)) Size (End ltac:(discriminate)) (snapshot_values_regions (x::xs) base _))). }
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
  program_ok md ge -> SelectRuntime.ready w md c -> LocatedReplay.replay md ge c l ->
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
  pose proof (replay_one _ _ _ _ _ _ Program Ready Replay CallStep eq_refl) as Old.
  destruct (copy_packet w md c ge suspended m fuel g xs first init base fixed Program Ready Old End Load Words Fresh)
    as [Step Path]. split; [eapply rt_trans; [apply rt_step; exact CallStep|apply rt_step; exact Step]|exact Path].
Qed.

(** The function pointer selects the body. The IR converts the fixed
    arguments but keeps the original words for the [[snapshot]]. *)
Lemma indirect_receipt w md c ge f st locals b rest j cs m fuel r q args name addr g xs ys conv first bs init base :
  let lo := layout_of md in let pm := lo_place lo g in let ptr := hidden m xs base in
  let fixed := bindings g ys in
  let saved := mkLFrame f st locals None (Exec b rest j) in
  let suspended := (saved,mkPending r conv)::cs in
  let l := mkLConfig (mkLFrame f st locals None (Exec b (RawCall r (Tmp q) args :: rest) j)) cs m fuel in
  let mid := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Snapshot xs (b_label first))) suspended m fuel in
  let dst := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) suspended (promoted m xs base) fuel in
  program_ok md ge -> SelectRuntime.ready w md c -> LocatedReplay.replay md ge c l ->
  (xs <> [] -> base + req_extent (packet_request xs) <= 2^48) ->
  value_x ge (view (lo_place lo f) st) F (Tmp q) = Some (WPtr (mkPtr addr (Fn name))) ->
  lookup name (ge_globals ge) = Some (mkPtr addr (Fn name)) ->
  map_option (arg_x ge (view (lo_place lo f) st)) args = Some xs ->
  find_fn ge name = Some (Defined g) -> indirect_call_conv g r args xs = Some (Converted ys conv) ->
  fn_blocks g = first::bs -> variadic_func g = true ->
  lookup va_snapshot fixed = None -> loaded pm (put va_snapshot ptr fixed) init ->
  forallb snapshot_word xs = true -> (xs <> [] -> fresh m (packet_request xs) base) ->
  lstep ge lo l mid /\ lstep ge lo mid dst /\ LocatedReplay.replay md ge c dst.
Proof.
  intros lo pm ptr fixed saved suspended l mid dst Program Ready Replay End Q Global Args Find Conv Blocks Var Absent Load Words Fresh.
  assert (Len : length ys = length (fn_params g)).
  { unfold indirect_call_conv in Conv. cbv zeta in Conv. rewrite length_map in Conv.
    destruct (Nat.ltb _ _) eqn:Enough; [discriminate|]. apply Nat.ltb_ge in Enough.
    destruct (map2_option _ _ _) as [zs|] eqn:Eq in Conv; [|discriminate]. injection Conv as <- _.
    assert (Size : forall (X Y Z : Type) (op : X -> Y -> option Z) us vs ws,
      map2_option op us vs = Some ws -> length ws = length us).
    { intros X Y Z op us. induction us as [|x us IH]; intros [|y vs] ws E; try discriminate.
      - now injection E as <-.
      - cbn in E. destruct (op x y); [|discriminate]. destruct (map2_option op us vs) eqn:T; [|discriminate].
        injection E as <-. cbn. now rewrite (IH _ _ T). }
    rewrite (Size _ _ _ _ _ _ _ Eq),length_combine,!length_map,length_firstn. lia. }
  assert (Checked : function_check_res ge (mkPtr addr (Fn name)) = Some ok).
  { unfold function_check_res. cbn. now rewrite Global,Z.eqb_refl. }
  set (fr := Semantics.mkFrame g fixed (SelectLocalStart.pending g) None (Snapshot xs (b_label first))).
  assert (Frame : packet_frame g (ys,xs) = Some fr).
  { unfold packet_frame. rewrite Blocks,Var,<- Len,Nat.ltb_irrefl,firstn_all. reflexivity. }
  assert (CallStep : lstep ge lo l mid).
  { eapply lstep_call with (s0:=st) (suspended:=frame_of lo saved)
      (c':=mkConfig fr ((frame_of lo saved,mkPending r conv)::callers_of lo cs) m fuel);
      [apply loses_same|apply step_next|reflexivity|].
    - cbn -[value_x view map_option find_fn function_check_res indirect_call_conv packet_frame] in Q,Args |- *.
      rewrite Q. cbn -[view map_option find_fn function_check_res indirect_call_conv packet_frame]. rewrite Args,Checked.
      cbn -[find_fn indirect_call_conv packet_frame]. rewrite Find,Conv. cbn -[packet_frame]. now rewrite Frame.
    - intros n k x Temp Read. apply (Load n k x Temp). change (lookup n fixed = Some x) in Read.
      rewrite Single.lookup_put_ne; [exact Read|congruence]. }
  split; [exact CallStep|]. pose proof (replay_one _ _ _ _ _ _ Program Ready Replay CallStep eq_refl) as Old.
  exact (copy_packet w md c ge suspended m fuel g xs first init base fixed Program Ready Old End Load Words Fresh).
Qed.
