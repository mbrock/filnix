(** A pointer occupies two words in the stack [[frame]]. The same
    aligned offset selects its address in the payload and its
    [[lower]] in the array that follows the count word. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64File Amd64AuditEffect Amd64Flow Amd64Procedure Located SelectSpill
  Amd64Step Amd64LocalAccess SelectRep SelectMoves SelectReturn SelectLocalInit SelectLet SelectFragment.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma pair_slots f pl rc x size obj root s u off :
  layout_ok f pl rc x size = true -> storage rc x = Some (obj,root) ->
  exit_area rc s u -> local_parameters off 8 8 -> local_pass off size 8 8 = true ->
  slot_ok rc s u (ls_payload obj-off) /\ slot_ok rc s u (ls_aux obj-8-off).
Proof.
  intros Test Found Area Params Pass.
  destruct (checked_slots _ _ _ _ _ _ _ _ _ Test Found Area) as (_ & _ & Slots).
  unfold layout_ok in Test. rewrite Found in Test. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Test.
  destruct Test as [[[[[[[[[[_ _] Fit] Pad] _] _] _] _] _] _] _].
  apply (local_pass_spec _ _ _ _ Params) in Pass as (Lo & Hi & Aligned).
  pose proof (Z.div_mod off 8 ltac:(lia)).
  pose proof (Z.div_mod (ls_padded obj) 8 ltac:(lia)).
  specialize (Slots (off/8) ltac:(lia)). now replace (8*(off/8)) with off in Slots by lia.
Qed.

Lemma shadow_access rc c s m u obj off :
  within c s -> slot_ok rc s u (ls_aux obj-8-off) -> get_reg S64 RBP u = stack s - 8 ->
  let p := at_slot s (ls_aux obj)+8+off in
  local_target obj LocalShadow off u = p /\ accessible S64 p u = true /\
  (forall v need, FileCall.owned c m v p 8 need).
Proof.
  intros Bounds Slot BP p.
  assert (At : p = get_reg S64 RBP u - (ls_aux obj-8-off)) by (unfold p,at_slot; lia).
  rewrite At. split.
  - unfold local_target,local_depth,eight.
    replace (get_reg S64 RBP u - (ls_aux obj-8)+off) with (get_reg S64 RBP u - (ls_aux obj-8-off)) by lia.
    apply wrap_small. destruct Slot as [Range _ _ Pos _ _ _ _]. pose proof (get_reg_range S64 RBP u).
    unfold at_slot in *. lia.
  - split.
    + rewrite <- At. replace p with (at_slot s (ls_aux obj-8-off)) by (unfold p,at_slot; lia).
      exact (slot_backed _ _ _ _ Slot).
    + intros v need. left. destruct Bounds. pose proof (slot_limit _ _ _ _ Slot). pose proof (slot_range _ _ _ _ Slot).
      unfold at_slot,stack_slack in *. lia.
Qed.

Lemma read_pair {rt code} (a : addresses rt code) c lo l u p q :
  get_reg S64 RAX u = p -> get_reg S64 RDX u = q ->
  accessible S64 p u = true -> accessible S64 q u = true ->
  (forall v, FileCall.owned c (lc_mem l) v p 8 Read) -> FileCall.owned c (lc_mem l) u q 8 Read ->
  trace a c lo l (flat_map local_load_eff_lines [AuxRead;AddressRead]) u
    (eq (set_reg S64 RAX (read_at S64 (bytes u) p) (set_reg S64 RCX (read_at S64 (bytes u) q) u))).
Proof.
  intros P Q A B OwnP OwnQ. set (v := set_reg S64 RCX (read_at S64 (bytes u) q) u).
  assert (First : moves a c lo l u (local_load_eff_lines AuxRead) v).
  { assert (At : effective_address (mkAddress RDX 0) u = q).
    { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range. exact Q. }
    eapply decoded_move with (i:=ILoad S64 (mkAddress RDX 0) RCX); [auto|reflexivity| |].
    - intros x n r Touch. injection Touch as <- <- <-. now rewrite At.
    - intro h. cbn [Amd64Step.step]. now rewrite At,B. }
  assert (Second : moves a c lo l v (local_load_eff_lines AddressRead) (set_reg S64 RAX (read_at S64 (bytes u) p) v)).
  { assert (At : effective_address (mkAddress RAX 0) v = p).
    { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range. exact P. }
    eapply decoded_move with (i:=ILoad S64 (mkAddress RAX 0) RAX); [auto|reflexivity| |].
    - intros x n r Touch. injection Touch as <- <- <-. rewrite At. apply OwnP.
    - intro h. cbn [Amd64Step.step]. rewrite At. change (accessible S64 p v) with (accessible S64 p u). now rewrite A. }
  destruct First as (op & suf & args & E & Perm & Run). destruct Second as (op' & suf' & args' & E' & Perm' & Run').
  cbn [flat_map]. rewrite E,E'. split; [exact Perm|]. intros h pc. exists v. split; [apply Run|].
  split; [exact Perm'|]. intros g k. eexists. split; [apply Run'|reflexivity].
Qed.
