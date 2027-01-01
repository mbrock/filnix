(** The processor can use an address immediately after checking it.
    The IR gives the result of that check a name. We record this
    [[proof]] in the model without claiming that the processor saves
    an extra copy in a register or on the stack. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Plan Layout Fuse Amd64Word Amd64Memory Amd64IR Amd64Access Amd64FlightAdd Amd64RawLoad
  Located LocatedAllocation SelectRep SelectFragment SelectMoves SelectCompare SelectWindows.
From Backend Require LocatedLive SelectOffset.
Import ListNotations.
Local Open Scope Z_scope.

Definition only_ghosts (st last : store) :=
  inherits st last /\ (forall r, last (HReg r) = st (HReg r)) /\
  (forall d, last (HSlot d) = st (HSlot d)).

Lemma ghost_body pm rc s st last u : only_ghosts st last -> body pm rc s st u -> body pm rc s last u.
Proof.
  intros (_ & Reg & Slot) [Homes Frame]. constructor; [|exact Frame].
  intros x k h InT Occ. specialize (Homes x k h InT Occ).
  destruct h; [now rewrite Reg|now rewrite Slot|exact I].
Qed.

(** If the check fails, there is no result to use. Otherwise we keep
    the pointer together with the permission that justified the access. *)
Lemma check_binding ge lo f st locals cs b rest j m fuel q op args x cap result :
  let pm := lo_place lo f in
  let l := cursor f st locals cs b (Let q A op args :: rest) j m fuel in
  In (q,A) (pm_temps pm) -> (forall k, In (q,k) (pm_temps pm) -> k = A) ->
  pm_home pm q = HGhost q false ->
  inst_step ge (frame_of lo (lc_frame l)) m (Let q A op args) =
    Some (bind_res q (checked_res result (WPtr (mkPtr x cap))) (view pm st) locals m) ->
  (match op with CheckAhead _ _ _ _ _ => False | _ => True end) ->
  match result with
  | RVal _ => exists last, lstep ge lo l (cursor f last locals cs b rest j m fuel) /\
      only_ghosts st last /\ lookup q (view pm last) = Some (WPtr (mkPtr x cap))
  | RTrap why => lfinal ge lo l (Trap why)
  | RUnchecked why => lfinal ge lo l (Unchecked why)
  end.
Proof.
  intros pm l Member Unique Ghost Answer Immediate.
  set (cfg := config_of lo l).
  assert (Step : Semantics.step ge cfg = match result with
    | RVal _ => Next (at_code cfg b rest j (put q (WPtr (mkPtr x cap)) (view pm st)) m)
    | RTrap why => Done (Trap why)
    | RUnchecked why => Done (Unchecked why) end).
  { unfold cfg,l in *. cbn [Semantics.step config_of c_frame c_mem cursor lc_frame lc_mem frame_of lf_at lf_doomed fr_at fr_doomed] in Answer |- *.
    rewrite Answer. destruct op; try contradiction; destruct result; reflexivity. }
  destruct result as [[]|why|why]; [|exists st; split; [apply loses_same|exact Step]..].
  set (ptr := WPtr (mkPtr x cap)).
  destruct (replace_cell st (HGhost q false) (CWord ptr)) as (last & Other & Cell).
  assert (Read : read_temp pm last q A = Some ptr) by (unfold read_temp; now rewrite Ghost,Cell).
  exists last. split.
  - eapply lstep_local with (s0:=st) (s1:=st) (s2:=last)
      (c':=at_code cfg b rest j (put q ptr (view pm st)) m); try apply loses_same; try reflexivity.
    + apply step_next. exact Step.
    + change (writes pm [q] (view pm st) (put q ptr (view pm st)) st last). split.
      * intros d k InT Write. rewrite lookup_put_name in *.
        destruct (name_eqb d q) eqn:Eq.
        -- apply name_eqb_true in Eq. subst d. now rewrite (Unique k InT).
        -- apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
      * intros h Free. apply Other. intros ->. apply (Free q A Member (or_introl (or_introl eq_refl))). now left.
  - split.
    + split; [|split; intros; apply Other; discriminate]. intros h c H _.
      destruct (home_dec h (HGhost q false)) as [->|Ne]; [congruence|]. exists h. now rewrite Other in H.
    + apply LocatedLive.view_read; [exact (in_map fst _ _ Member)|]. intros k InT. now rewrite (Unique k InT).
Qed.

(** A copy takes the whole address from the integer operand. The
    pointer supplies only the [[lower]], so its address contributes
    zero to the sum that the processor checks. *)
Definition index_args p t y := match t with
  | SelectOffset.Unchanged => [FValue y]
  | _ => [FAddress (Tmp p); FValue y] end.
Definition index_base (delta : option (SelectOffset.adjustment * value)) (x : Z) :=
  match delta with Some (SelectOffset.Unchanged,_) => 0 | _ => x end.
Definition displacement_of t (n : Z) := match t with SelectOffset.Decrease => -n | _ => n end.
Definition index_value ge env (z : SelectOffset.adjustment * value) amount := exists n,
  value_x ge env L (snd z) = Some (WInt (wrap S64 n)) /\ amount = displacement_of (fst z) n.

(** A folded [[flight]] gets the address from one input and the
    [[capability]] from its donor. The donor supplies the root for
    the new ghost even when the two inputs name different objects. *)
Lemma flight_binding_from ge lo f st locals cs b rest j m fuel p donor d delta amount x source y0 cap :
  let pm := lo_place lo f in
  index_value ge (view pm st) delta amount ->
  lookup p (view pm st) = Some (WPtr (mkPtr x source)) ->
  lookup donor (view pm st) = Some (WPtr (mkPtr y0 cap)) -> st (pm_lower pm donor) = CCap cap ->
  In (d,P) (pm_temps pm) -> (forall k, In (d,k) (pm_temps pm) -> k = P) ->
  pm_home pm d = HGhost d false -> pm_lower pm d = HGhost d true ->
  exists last, lstep ge lo (cursor f st locals cs b (Flight d (SelectOffset.adjust_op (fst delta)) (index_args p (fst delta) (snd delta)) (LowerOf (Tmp donor)) :: rest) j m fuel)
    (cursor f last locals cs b rest j m fuel) /\ only_ghosts st last /\
    lookup d (view pm last) = Some (WPtr (mkPtr (raw_address (index_base (Some delta) x) amount) cap)).
Proof.
  intros pm (num & Offset & ->) Input Donor Root Member Unique Home Lower.
  set (amount := displacement_of (fst delta) num).
  set (y := raw_address (index_base (Some delta) x) amount). set (ptr := WPtr (mkPtr y cap)).
  destruct (replace_cell st (HGhost d true) (CCap cap)) as (mid & Other & Base).
  destruct (replace_cell mid (HGhost d false) (CWord (WInt y))) as (last & Keep & Cell).
  assert (Read : read_temp pm last d P = Some ptr).
  { unfold read_temp. rewrite Home,Lower,Cell,Keep,Base by discriminate. reflexivity. }
  exists last. split.
  - set (cfg := config_of lo (cursor f st locals cs b rest j m fuel)).
    eapply lstep_local with (s0:=st) (s1:=st) (s2:=last)
      (c':=at_code cfg b rest j (put d ptr (view pm st)) m); try apply loses_same; try reflexivity.
    + apply step_next. destruct delta as [[] arg]; cbn [snd] in Offset;
        cbn [Semantics.step config_of with_store cursor c_frame frame_of fr_at fr_doomed
          c_mem lc_frame lc_mem lf_at lf_doomed inst_step fr_env value_x lf_store lf_fn map_option flight_arg_x flight_cap index_args fst snd];
        fold pm; rewrite ?Input,Offset,Donor; unfold ptr,y,amount; cbn [index_base displacement_of fst].
      * replace (raw_address x num) with (wrap S64 (wrap S64 x + wrap S64 num)) by now rewrite wrap_add_l,wrap_add_r. reflexivity.
      * replace (raw_address x (-num)) with (wrap S64 (wrap S64 x - wrap S64 num)) by now rewrite wrap_sub_l,wrap_sub_r. reflexivity.
      * unfold raw_address. rewrite Z.add_0_l. reflexivity.
    + change (writes pm [d] (view pm st) (put d ptr (view pm st)) st last). split.
      * intros z k InT Write. rewrite lookup_put_name in *.
        destruct (name_eqb z d) eqn:Eq.
        -- apply name_eqb_true in Eq. subst z. now rewrite (Unique k InT).
        -- apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
      * intros h Free. specialize (Free d P Member (or_introl (or_introl eq_refl))).
        unfold occupies in Free. rewrite Home,Lower in Free. rewrite Keep,Other by tauto. reflexivity.
  - split.
    + split; [|split; intros; now rewrite Keep,Other by discriminate]. intros h c H _.
      destruct (home_dec h (HGhost d false)) as [->|Ne]; [congruence|]. rewrite Keep in H by assumption.
      destruct (home_dec h (HGhost d true)) as [->|Diff].
      * exists (pm_lower pm donor). congruence.
      * exists h. now rewrite Other in H.
    + apply LocatedLive.view_read; [exact (in_map fst _ _ Member)|]. intros k InT. now rewrite (Unique k InT).
Qed.

Definition flight_binding ge lo f st locals cs b rest j m fuel p d delta amount x cap :=
  fun offset input => flight_binding_from ge lo f st locals cs b rest j m fuel p p d delta amount x cap x cap
    offset input input.

(** The raw load uses the proof's address. The access check may
    cover a larger span, but only the bytes of the load contribute
    to the integer that the destination receives. *)
Lemma raw_result ge fr m q base off x cap t k z d :
  lookup q (fr_env fr) = Some (WPtr (mkPtr base cap)) -> raw_address base off = x ->
  integer_load t k = Some z -> access_res m x cap (Z.of_nat (size_bytes z)) Read 1 = Some ok ->
  let val := loaded_integer t k (load_bytes m x (Z.of_nat (size_bytes z))) in
  inst_step ge fr m (Let d k (RawLoad t off) [Tmp q]) =
    Some (IContinue (put d (WInt val) (fr_env fr)) (fr_locals fr) m).
Proof.
  intros Input Exact Width Pass val.
  cbn [inst_step op_arg_classes map2_option value_x]. rewrite Input.
  cbn [word_at_class op_res op_res_int ptr_addr ptr_cap].
  rewrite Exact, (integer_load_ok _ _ _ _ _ _ Width Pass). destruct k; reflexivity.
Qed.
