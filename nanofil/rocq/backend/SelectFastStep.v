(** A call through a pointer normally converts its arguments and
    checks how many words the callee will return. When the classes
    agree, the callee receives the original packet and the caller
    needs no conversion on return. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Plan Layout Regs Located LocatedAllocation SelectPacket SelectCall SelectResult.
From Backend Require Import Amd64IR SelectMoves SelectFragment SelectCompare SelectAccessStep SelectLiveness.
Import ListNotations.

Lemma packet_conversion rc s u e R args xs zs g d : packed rc s u e R args xs zs ->
  map fst (fn_params g) = map arg_class args ->
  (fn_ret g = result_type rc d \/ (fn_ret g = RClass L /\ result_type rc d = RClass W)) ->
  indirect_call_conv g (result_binding rc d) args xs = Some (Converted xs None).
Proof.
  intros Given Params Ret.
  assert (Map : map2_option (fun ft x => generic_word (fst ft) (snd ft) x)
    (combine (map arg_class args) (map arg_class args)) xs = Some xs).
  { clear Params. induction Given; [reflexivity|destruct half|]; cbn [map arg_class combine map2_option generic_word];
      now rewrite IHGiven. }
  destruct (packed_size _ _ _ _ _ _ _ _ Given) as [Len _].
  unfold indirect_call_conv. rewrite Params. cbv zeta. rewrite length_map, Nat.ltb_irrefl, firstn_all.
  replace (firstn (length args) xs) with xs by (rewrite <- Len; now rewrite firstn_all).
  change (map (fun a => match a with Arg k _ => k end) args) with (map arg_class args).
  destruct Ret as [Ret|[Ret Narrow]]; rewrite Ret.
  2: { destruct d as [[n|]|n]; try discriminate. cbn [result_type destination_type] in Narrow.
       unfold result_binding,destination_result. destruct (temp_is_w rc n); [now rewrite Map|discriminate]. }
  destruct d as [[n|]|n]; [unfold result_binding,result_type,destination_result,destination_type; destruct (temp_is_w rc n)| |];
    cbn [result_binding result_type destination_type destination_result return_words result_words length Nat.ltb Nat.leb];
    now rewrite Map.
Qed.

(** The IR gives the checked pointer a new name. The machine can
    keep the old pointer in place without making a second copy. *)
Lemma function_binding ge lo f st locals cs b rest j m fuel q p n base :
  let pm := lo_place lo f in let ptr := WPtr (mkPtr base (Fn n)) in
  let l := cursor f st locals cs b (Let q F CheckFunction [Tmp p] :: rest) j m fuel in
  In (q,F) (pm_temps pm) -> (forall k, In (q,k) (function_temps f) -> k = F) ->
  pm_temps pm = function_temps f -> pm_home pm q = HGhost q false ->
  lookup p (view pm st) = Some ptr -> function_check_res ge (mkPtr base (Fn n)) = Some ok ->
  exists last, local_path ge lo [] l (cursor f last locals cs b rest j m fuel) /\
    only_ghosts st last /\ lookup q (view pm last) = Some ptr.
Proof.
  intros pm ptr l Member Unique Temps Ghost Input Checked.
  destruct (replace_cell st (HGhost q false) (CWord ptr)) as (last & Other & Cell).
  assert (Read : read_temp pm last q F = Some ptr) by (unfold read_temp; now rewrite Ghost,Cell).
  exists last. split.
  - apply rt_step. split.
    + eapply lstep_local with (s0:=st) (s1:=st) (s2:=last)
        (c':=at_code (config_of lo l) b rest j (put q ptr (view pm st)) m); try apply loses_same; try reflexivity.
      * apply step_next. unfold l. cbn -[view lookup function_check_res]. fold pm. rewrite Input.
        unfold ptr. cbn -[view function_check_res]. now rewrite Checked.
      * change (writes pm [q] (view pm st) (put q ptr (view pm st)) st last). split.
        -- intros d k InT Write. rewrite lookup_put_name in *. destruct (name_eqb d q) eqn:Eq.
           ++ apply name_eqb_true in Eq. subst d. rewrite Temps in InT. now rewrite (Unique k InT).
           ++ apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
        -- intros h Free. apply Other. intros ->. apply (Free q F Member (or_introl (or_introl eq_refl))). now left.
    + split; [reflexivity|]. split; [reflexivity|]. intros d Class [<-|[]]. discriminate (Unique P Class).
  - split.
    + split; [|split; intros; apply Other; discriminate]. intros h c H _.
      destruct (home_dec h (HGhost q false)) as [->|Ne]; [congruence|]. exists h. now rewrite Other in H.
    + apply LocatedLive.view_read; [exact (in_map fst _ _ Member)|]. intros k InT. rewrite Temps in InT. now rewrite (Unique k InT).
Qed.

Lemma raw_suspend ge lo f st locals b rest j cs m fuel res q n base args g xs fr init :
  let e := view (lo_place lo f) st in
  lookup q e = Some (WPtr (mkPtr base (Fn n))) ->
  function_check_res ge (mkPtr base (Fn n)) = Some ok ->
  map_option (arg_x ge e) args = Some xs -> find_fn ge n = Some (Defined g) ->
  indirect_call_conv g res args xs = Some (Converted xs None) -> call_frame g xs = Some fr ->
  loaded (lo_place lo (fr_fn fr)) (fr_env fr) init ->
  let saved := mkLFrame f st locals None (Exec b rest j) in
  lstep ge lo (mkLConfig (mkLFrame f st locals None (Exec b (RawCall res (Tmp q) args :: rest) j)) cs m fuel)
    (mkLConfig (Located.placed fr init) ((saved,mkPending res None)::cs) m fuel).
Proof.
  intros e Q Checked Args Find Conv Frame Load saved. subst e.
  eapply lstep_call with (s0:=st) (suspended:=frame_of lo saved)
    (c':=mkConfig fr ((frame_of lo saved,mkPending res None)::callers_of lo cs) m fuel);
    [apply loses_same|apply step_next|reflexivity|exact Load].
  change (packet_frame g (xs,xs) = Some fr) in Frame.
  cbn -[view lookup map_option find_fn function_check_res indirect_call_conv packet_frame]. rewrite Q.
  cbn -[view map_option find_fn function_check_res indirect_call_conv packet_frame]. rewrite Args,Checked.
  cbn -[find_fn indirect_call_conv packet_frame]. rewrite Find,Conv. cbn -[packet_frame]. now rewrite Frame.
Qed.
