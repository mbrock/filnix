(** A private call reserves the same stack space as a public call.
    Its fifth and sixth words travel in registers, so the callee must
    skip the first two slots when it reads the remaining words. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AuditWorld Amd64Survives Amd64AuditInterface Amd64StaticUsesLines Amd64EmitListing
  Amd64Labels Located LocatedAllocation Gimso SelectDriver SelectRep SelectInstall SelectHomes SelectPacket SelectOutgoing.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition direct_location (private : bool) loc := match private,loc with
  | true,LocStack i => if i =? 0 then LocReg "si" else if i =? 1 then LocReg "a" else loc
  | _,_ => loc end.

Definition direct_mode md f := match Abi.lower_function (Abi.module_symbols md) f with
  | Some pl => has_private_entry (entry_plan f pl)
  | None => false end.

Definition direct_args md f := sources (fn_params f) (map (direct_location (direct_mode md f)) (inputs f)) [].

Lemma register_args md f : (forall i, ~ In (LocStack i) (inputs f)) -> direct_args md f = args_of f.
Proof.
  intro No. unfold direct_args,args_of. f_equal. rewrite <- (map_id (inputs f)) at 2.
  apply map_ext_in. intros [r|r|i] At; [destruct (direct_mode md f)|destruct (direct_mode md f)|now elim (No i)]; reflexivity.
Qed.

(** The private caller jumps past the public shim. We start with the
    registers as they stand at the call, and check each copy into a
    home. RSI and RAX are sources for these copies only. The collector
    still uses the function's original root list. *)
Definition direct_image f pl rc := compute rc f (symbolic_labels (allocated_tail f pl rc))
  (start_image Original) (transfers f pl rc).

Definition direct_check md f pl rc im := saved_image rc im && (origin_image f rc im &&
  (SelectMapEntry.check_entry_slots rc pl im (direct_args md f) &&
  parameters im (allocated_placement f pl rc) (direct_args md f) (RSI :: RAX :: incoming_registers pl))).

Definition direct_seed rt md c e st :=
  let sy := Abi.module_symbols md in let f := call_function c in
  exists pl rc im, Abi.lower_function sy f = Some pl /\ allocated_context sy f pl = Some rc /\
    direct_image f pl rc = Some im /\ direct_check md f pl rc im = true /\
    st = seed rt c im (allocated_placement f pl rc) (direct_args md f) e.

Lemma direct_seed_unique rt md c e st st' : direct_seed rt md c e st -> direct_seed rt md c e st' -> st = st'.
Proof.
  intros (pl & rc & im & P & C & I & _ & ->) (pl' & rc' & im' & P' & C' & I' & _ & ->).
  rewrite P in P'. injection P' as <-. rewrite C in C'. injection C' as <-. rewrite I in I'. now injection I' as <-.
Qed.

Lemma register_shim sy f pl rc : variadic_func f = false ->
  (forall i, ~ In (LocStack i) (inputs f)) -> Abi.lower_function sy f = Some pl ->
  has_private_entry (entry_plan f pl) = true ->
  shim f pl rc = [label (private_label (cx_name (rc_cx rc)))].
Proof.
  intros Fixed No P Private. unfold shim. rewrite Private.
  unfold has_private_entry in Private. apply andb_true_iff in Private as [_ Ret].
  destruct (pl_return _) eqn:Protocol; [|discriminate].
  assert (Params : pl_incoming (entry_plan f pl) = Abi.fast_params (fn_params f)).
  { pose proof (lowered_words _ _ _ P) as Words. unfold Abi.body_params in Words. rewrite Fixed in Words.
    unfold entry_plan,share_param_lowers. destruct (shared_flights _); exact Words. }
  rewrite Params. unfold inputs in No. destruct (typed_locations _ _) as [[ls ns] nx]. cbn [fst] in No.
  enough (forall ws, private_shim_acc ws ls [] = []) as Empty by (rewrite Empty; reflexivity).
  induction ls as [|[r|r|i] ls IH]; intros [|w ws]; try reflexivity;
    try (apply IH; intros j Hit; apply (No j); now right). elim (No i). now left.
Qed.

Lemma register_seed rt md c e st : variadic_func (call_function c) = false ->
  (forall i, ~ In (LocStack i) (inputs (call_function c))) -> direct_seed rt md c e st ->
  st = initial_store rt (Abi.module_symbols md) c e.
Proof.
  intros Fixed No (pl & rc & im & P & C & I & _ & ->).
  rewrite register_args by exact No. unfold initial_store. rewrite P,C.
  assert (Shim : shim_regs (call_function c) Original (shim (call_function c) pl rc) = Some Original).
  { destruct (has_private_entry (entry_plan (call_function c) pl)) eqn:H.
    - now rewrite (register_shim _ _ _ _ Fixed No P H).
    - unfold shim. now rewrite H. }
  unfold final_image. rewrite Shim. unfold direct_image in I. now rewrite I.
Qed.

Lemma unchanged_inputs md f pl rc im : direct_args md f = args_of f ->
  saved_image rc im = true -> origin_image f rc im = true ->
  SelectMapEntry.check_entry_slots rc pl im (args_of f) = true ->
  parameters im (allocated_placement f pl rc) (args_of f) (incoming_registers pl) = true ->
  direct_check md f pl rc im = true.
Proof.
  intros Same Saved Origin Slots Params. unfold direct_check. rewrite Saved,Origin,Same,Slots.
  unfold parameters in *. apply forallb_forall. intros [n k] Member.
  apply forallb_forall with (x:=(n,k)) in Params; [|exact Member].
  cbn [fst snd] in Params |- *. unfold check_parameter in *.
  destruct (lookup n (args_of f)) as [[t loc|addr low]|]; try exact Params.
  destruct k; try exact Params. rewrite !andb_true_iff in Params |- *.
  unfold lower_ok in *. destruct (from_location low) as [[]|]; try tauto.
  cbn [existsb]. rewrite !orb_true_iff. tauto.
Qed.

Lemma register_direct rt md c e pl rc im :
  let f := call_function c in let sy := Abi.module_symbols md in
  variadic_func f = false -> (forall i, ~ In (LocStack i) (inputs f)) ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  shim_regs f Original (shim f pl rc) = Some Original -> final_image f pl rc = Some im ->
  saved_image rc im = true -> origin_image f rc im = true ->
  SelectMapEntry.check_entry_slots rc pl im (args_of f) = true ->
  parameters im (allocated_placement f pl rc) (args_of f) (incoming_registers pl) = true ->
  direct_seed rt md c e (initial_store rt sy c e).
Proof.
  intros f sy Fixed No Plan Ctx Shim Image Saved Origin Slots Params.
  set (st := seed rt c im (allocated_placement f pl rc) (direct_args md f) e).
  assert (Seed : direct_seed rt md c e st).
  { exists pl,rc,im. split; [exact Plan|]. split; [exact Ctx|]. split.
    - unfold final_image in Image. now rewrite Shim in Image.
    - split; [|reflexivity]. exact (unchanged_inputs md f pl rc im (register_args md f No) Saved Origin Slots Params). }
  unfold sy. now rewrite <- (register_seed _ _ _ _ _ Fixed No Seed).
Qed.

Fixpoint slots_from (i : Z) (zs : list Z) := match zs with
  | [] => [] | _::tail => LocStack i :: slots_from (i+1) tail end.

Lemma wire_locations ks zs : List.length ks = List.length zs -> Forall (fun k => float_class k = false) ks ->
  forall rs i, fst (fst (bank_locations ks (map fst rs) 0 i)) =
    map loc (firstn (List.length zs) rs) ++ slots_from i (skipn (List.length rs) zs).
Proof.
  intros Len Types. revert zs Len. induction Types as [|k ks Int Types IH]; intros [|z zs] Len rs i; try discriminate.
  - destruct rs; reflexivity.
  - injection Len as Len. cbn [bank_locations]. rewrite Int. destruct rs as [|r rs].
    + specialize (IH zs Len [] (i+1)). cbn [map List.length skipn] in IH |- *.
      destruct (bank_locations _ _ _ _) as [[ls n] x]. rewrite firstn_nil in IH. cbn [fst] in IH |- *. now rewrite IH.
    + specialize (IH zs Len rs i). cbn [map List.length firstn skipn].
      destruct (bank_locations _ _ _ _) as [[ls n] x]. cbn [fst] in IH |- *. now rewrite IH.
Qed.

Lemma stack_received w private zs i : (private = false \/ 2 <= i) ->
  stack_values (initial w) (Amd64AuditWorld.sp w + 8 + 8*i) zs ->
  Forall2 (fun l z => incoming w l = Some z) (map (direct_location private) (slots_from i zs)) zs.
Proof.
  revert i. induction zs as [|z zs IH]; intros i Start Words; [constructor|].
  destruct Words as [Here More]. cbn [slots_from map]. constructor.
  - replace (direct_location private (LocStack i)) with (LocStack i).
    + cbn [incoming]. now rewrite Here.
    + destruct private; [|reflexivity]. destruct Start as [Bad|Range]; [discriminate|]. cbn [direct_location].
      destruct (i =? 0) eqn:A,(i =? 1) eqn:B; try reflexivity; apply Z.eqb_eq in A || apply Z.eqb_eq in B; lia.
  - apply IH; [intuition lia|]. replace (Amd64AuditWorld.sp w + 8 + 8*(i+1)) with (Amd64AuditWorld.sp w + 8 + 8*i + 8) by lia. exact More.
Qed.

(** The return address occupies the first eight bytes. Every real
    stack argument follows it in order. A private call leaves two
    holes, and either convention can leave one final word of padding. *)
Definition overflow_words (private : bool) v zs :=
  if private then
    (match zs with [] => True | x::xs => get_reg S64 RSI v = x /\
      match xs with [] => True | y::_ => get_reg S64 RAX v = y end end) /\
    stack_values v (stack v + 24) (skipn 2 zs)
  else stack_values v (stack v + 8) zs.

Lemma overflow_received w private zs : overflow_words private (initial w) zs ->
  Forall2 (fun l z => incoming w l = Some z) (map (direct_location private) (slots_from 0 zs)) zs.
Proof.
  destruct private.
  - intros [Regs Words]. destruct zs as [|x xs]; [constructor|]. destruct Regs as [X Y].
    constructor; [change (Some (get_reg S64 RSI (initial w)) = Some x); now rewrite X|].
    destruct xs as [|y ys]; [constructor|]. constructor.
    + change (Some (get_reg S64 RAX (initial w)) = Some y). now rewrite Y.
    + apply (stack_received w true ys 2); [right; lia|].
      change (stack_values (initial w) (stack (initial w) + 8 + 8*2) ys).
      replace (stack (initial w) + 8 + 8*2) with (stack (initial w) + 24) by lia. exact Words.
  - intro Words. apply stack_received; [now left|]. rewrite Z.mul_0_r,Z.add_0_r. exact Words.
Qed.

Lemma direct_words private rc s u e R args xs zs f w : packed rc s u e R args xs zs ->
  map fst (fn_params f) = map arg_class args ->
  (forall r, In r (firstn (List.length zs) bank) -> get_reg S64 (snd r) (initial w) = get_reg S64 (snd r) (place bank zs u)) ->
  overflow_words private (initial w) (skipn 4 zs) ->
  Forall2 (fun l z => incoming w l = Some z) (map (direct_location private) (inputs f)) zs.
Proof.
  intros Given Params Read Extra.
  assert (Types : Forall (fun k => float_class k = false) (map word_class (Abi.fast_args args))).
  { clear Params Read Extra. induction Given; [constructor|destruct half|]; unfold Abi.fast_args in *;
      cbn; repeat constructor; assumption. }
  assert (Wide : Forall (fun z => wrap S64 z = z) zs).
  { clear Params Read Extra Types. induction Given; constructor; try assumption.
    - apply wrap_wider. destruct half; cbn; lia.
    - apply wrap_wrap.
    - now constructor. }
  pose proof (proj2 (packed_size _ _ _ _ _ _ _ _ Given)) as Size.
  unfold inputs,typed_locations. rewrite (packed_classes _ _ _ _ _ _ _ _ _ Given Params).
  change (form_short_regs Registers) with (map fst bank).
  rewrite (wire_locations (map word_class (Abi.fast_args args)) zs ltac:(now rewrite length_map) Types bank 0),map_app.
  rewrite map_map. replace (fun r => direct_location private (loc r)) with loc by (destruct private; reflexivity).
  rewrite <- (firstn_skipn 4 zs) at 3. apply Forall2_app; [|now apply overflow_received].
  assert (First : firstn (List.length (firstn 4 zs)) bank = firstn (List.length zs) bank).
  { rewrite length_firstn. destruct (List.length zs) as [|[|[|[|[|n]]]]]; reflexivity. }
  pose proof (placed_words bank (firstn 4 zs) u w) as Registers. rewrite First in Registers.
  apply Registers; [apply incl_refl|repeat constructor; cbn; intuition discriminate| | |].
  - rewrite length_firstn. cbn [bank List.length]. lia.
  - rewrite <- (firstn_skipn 4 zs) in Wide. now apply Forall_app in Wide as [Left Right].
  - intros r H. rewrite Read by assumption. destruct zs as [|x [|y [|z [|t [|q tail]]]]]; reflexivity.
Qed.

Lemma direct_received private rc s u e R args xs zs f w : packed rc s u e R args xs zs ->
  map fst (fn_params f) = map arg_class args ->
  (forall n k, In (k,n) (fn_params f) -> In (P,n) (fn_params f) -> k = P) ->
  (forall r, In r (firstn (List.length zs) bank) -> get_reg S64 (snd r) (initial w) = get_reg S64 (snd r) (place bank zs u)) ->
  overflow_words private (initial w) (skipn 4 zs) ->
  paired_at w R (fn_params f) [] (sources (fn_params f) (map (direct_location private) (inputs f)) []) (bindings f xs).
Proof.
  intros Given Params Unique Read Extra. unfold bindings.
  eapply packed_bind; [exact Given|exact Params|apply incl_refl|exact Unique| |now intros n].
  exact (direct_words private _ _ _ _ _ _ _ _ _ _ Given Params Read Extra).
Qed.
