(** A function can read a local only if it owns every byte it reads.
    We locate those bytes in the stack [[frame]] and show that they
    hold the value the IR reads from the same part of the object. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64AuditEffect
  Amd64LocalAccess Amd64LocalAccessGuard Located LocatedMemory Gimso SelectRep SelectMoves
  SelectFragment SelectReturn SelectLocalState SelectLocalInit.
Local Open Scope Z_scope.

Lemma bytes_agree n b c a p : (forall i, 0 <= i < Z.of_nat n -> b (a+i) mod 256 = c (p+i) mod 256) ->
  read_bytes n b a = read_bytes n c p.
Proof.
  revert a p. induction n as [|n IH]; intros a p Same; [reflexivity|].
  pose proof (Same 0 ltac:(lia)) as First. rewrite !Z.add_0_r in First.
  cbn [read_bytes]. rewrite First. f_equal. f_equal. apply IH.
  intros i Range. rewrite <- !Z.add_assoc. apply Same. lia.
Qed.

Lemma payload space f pl rc s u m x size base obj off n r al z c :
  installed space rc s u m x size base -> layout_ok f pl rc x size = true ->
  nm_find x (cx_locals (rc_cx rc)) = Some obj ->
  exit_area rc s u -> within c s -> get_reg S64 RBP u = stack s - 8 -> canonical_memory m ->
  local_parameters off n al -> local_pass off size n al = true -> operand_size z <= n ->
  let p := at_slot s (ls_payload obj)+off in
  access_res m (addr base+off) (Obj base) n r al = Some ok /\
  local_target obj LocalPayload off u = p /\ accessible z p u = true /\
  (forall v need, FileCall.owned c m v p (operand_size z) need) /\ read_at z (bytes u) p = load_bytes m (addr base+off) (operand_size z).
Proof.
  intros (_ & _ & Al & Region & _ & o & root & Obj & Size & Root & _ & _ & Data)
    Test Found Area [Top Limit] BP Canon Params Pass Width p.
  rewrite Found in Obj. injection Obj as <-.
  assert (Storage : storage rc x = Some (obj,root)) by (unfold storage; now rewrite Found,Root).
  destruct (checked_slots _ _ _ _ _ _ _ _ _ Test Storage Area) as (_ & _ & Slots).
  unfold layout_ok in Test. rewrite Storage in Test. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Test.
  destruct Test as [[[[[[[[[[_ _] Fits] Pad] _] _] _] _] _] _] _].
  assert (Aligned : addr base mod al = 0).
  { apply Z.mod_divide in Al; [|lia]. apply Z.mod_divide; [destruct Params as (_ & _ & H); lia|].
    eapply Z.divide_trans; [|exact Al]. destruct Params as (_ & _ & [->|[->|[->|[->| ->]]]]);
      (apply Z.mod_divide; [lia|reflexivity]). }
  pose proof (local_access_decision _ _ _ size _ _ r _ Params Aligned Region eq_refl) as Result.
  rewrite Pass in Result. split; [destruct (access_res _ _ _ _ _ _) as [[[]| |]|]; try discriminate; reflexivity|].
  apply (local_pass_spec _ _ _ _ Params) in Pass as (Low & High & _).
  assert (Positive : 0 < operand_size z) by (destruct z; reflexivity).
  assert (Multiple : ls_padded obj = 8*(ls_padded obj/8)) by (pose proof (Z.div_mod (ls_padded obj) 8 ltac:(lia)); lia).
  assert (Each : forall i, 0 <= i < operand_size z ->
    0 <= p+i < stack s-8 /\ limit s-16 <= p+i /\ mapped u (p+i) = true).
  { intros i Range. set (j := off+i). pose proof (Z.div_mod j 8 ltac:(lia)). pose proof (Z.mod_pos_bound j 8 ltac:(lia)).
    pose proof (proj1 (Slots (j/8) ltac:(unfold j in *; lia))) as Slot.
    destruct Slot as [RangeD _ _ Pos Bound Map _ _].
    apply all_mapped_spec with (i:=j mod 8) in Map; [|exact H0].
    replace (at_slot s (ls_payload obj-8*(j/8))+j mod 8) with (p+i) in Map by (unfold p,at_slot,j in *; lia).
    split; [|split; [|exact Map]]; unfold p,at_slot,j in *; lia. }
  pose proof (Each 0 ltac:(lia)) as (Lo & Min & _). pose proof (Each (operand_size z-1) ltac:(lia)) as (Hi & _).
  split.
  - unfold local_target,local_depth. rewrite BP. apply wrap_small. pose proof (get_reg_range S64 RSP s).
    unfold p,at_slot,stack in *. lia.
  - split; [apply all_mapped_spec; intros i I; exact (proj2 (proj2 (Each i I)))|]. split.
    + intros v need. left. unfold stack_slack. lia.
    + transitivity (read_at z (m_bytes m) (addr base+off)).
      * apply bytes_agree. intros i I. unfold p. rewrite <- !Z.add_assoc. apply Data. unfold operand_size in *. lia.
      * apply read_at_load_bytes. intros; apply Canon.
Qed.
