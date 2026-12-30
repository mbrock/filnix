(** A call to the collector can overwrite registers between the
    [[check]] and the store. The IR keeps the checked address in a
    separate cell that no machine register can overwrite. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Machine Located LocatedAllocation
  LocatedLive Gimso Fuse SelectDriver SelectRuntimePoll SelectCompare SelectLiveness.
Import ListNotations.
Local Open Scope Z_scope.

Definition pointer_effects (atomic : bool) := if atomic then Validate.atomic_store_effects else Validate.store_effects.

Definition pointer_write (atomic : bool) m x addr tag := if atomic then store_atomic m x (mkPtr addr tag)
  else store_aux (store_bytes m x 8 addr) x tag.

Lemma clear_path ge md f st locals cs b locs rest j m fuel val q x cap t addr tag atomic :
  let lo := layout_of md in let pm := lo_place lo f in
  let i := RawStorePointer 0 val (Tmp q) (pointer_effects atomic) in
  let l := cursor f st locals cs b (i :: locs ++ rest) j m fuel in
  prepared_insts locs = [] -> pm_home pm q = HGhost q false ->
  (forall k, In (q,k) (pm_temps pm) -> k = A) ->
  lookup q (view pm st) = Some (WPtr (mkPtr x cap)) -> raw_address x 0 = x ->
  value_x ge (view pm (after_poll st t)) P val = Some (WPtr (mkPtr addr tag)) ->
  access_res m x cap 8 Write 8 = Some ok ->
  local_path ge lo [] l (cursor f (after_poll st t) locals cs b rest j
    (pointer_write atomic m x addr tag) fuel).
Proof.
  intros lo pm i l Skip Ghost Class Word Exact Source Access.
  assert (Read : lookup q (view pm (after_poll st t)) = lookup q (view pm st)).
  { apply view_kept. intros k Member h [->|[Eq _]]; [now rewrite Ghost|specialize (Class k Member); congruence]. }
  eapply rt_trans; [|exact (local_locations ge lo [] f (after_poll st t) locals cs b locs rest j _ fuel Skip)].
  apply rt_step. split; [|split; [reflexivity|split; [now destruct atomic|intros name _ []]]].
  eapply lstep_local with (s0:=after_poll st t) (s1:=after_poll st t) (s2:=after_poll st t)
    (c':=mkConfig (Semantics.mkFrame f (view pm (after_poll st t)) locals None (Exec b (locs ++ rest) j))
      (callers_of lo cs) (pointer_write atomic m x addr tag) fuel);
    try apply loses_same; try reflexivity.
  - intros h Keep. apply (poll_loses (Abi.module_symbols md) f st t h). intro Lost. apply Keep. now split.
  - apply step_next. unfold l,i,cursor. cbn [Semantics.step config_of with_store c_frame frame_of fr_at fr_doomed c_mem
      lc_frame lc_mem lf_at lf_doomed inst_step fr_env value_x lf_store lf_fn].
    fold pm. rewrite Source,Read,Word. cbn [word_at_class ptr_addr ptr_cap modulus]. rewrite Exact,Access. now destruct atomic.
  - apply writes_same.
Qed.
