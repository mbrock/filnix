(** A floating-point word starts in the same register or spill slot
    as an integer of the same width. Only the last move selects an
    XMM register. The thunk repeats that move after the getter. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject EmitThunk Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect Amd64Xmm
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64EmitIntegerLoad Amd64AuditDecodeProof
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectPacket SelectStack SelectReturn
  SelectSpill SelectStubReload SelectMixed SelectMixedWire SelectReservation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Loads.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.

Definition readable rc u (w : Plan.word) z := match w with Wf _ src =>
  forall v r, In r lanes -> sources_intact rc s u v ->
    moves a c lo l v (rword_reg_load rc src (fst r)) (set_reg S64 (snd r) z v) end.

Lemma argument_loads rc u e R args xs zs : exit_area rc s u -> get_reg S64 RBP u = stack s - 8 ->
  mixed rc s u e R args xs zs -> Forall2 (readable rc u) (Abi.fast_args args) zs.
Proof.
  intros Area BP Given. induction Given; [constructor| |].
  - assert (Move : readable rc u (Wf k (SrcVal k src)) (wrap (width half) x)).
    { intros v r Lane Same. replace (rword_reg_load rc (SrcVal k src) (fst r)) with
        (rload rc src (if half then W else L) (fst r)) by (destruct k; try discriminate; injection H as <-; reflexivity).
      eapply load_arg; [exact Area|exact BP|exact Lane|exact Same|].
      destruct src; try exact H0. destruct H0 as [_ Where]. destruct (nm_find _ _); [exact Where|].
      destruct Where as (d & Slot & Ok & Eq). exists d. split; [exact Slot|].
      split; [destruct half; [exact Ok|now apply slot_range in Ok]|exact Eq]. }
    destruct k; try discriminate; constructor; assumption.
  - change (Abi.fast_args (Arg P src::args)) with (Wf L (SrcAddr src)::Wf L (SrcLower src)::Abi.fast_args args).
    constructor; [|constructor; [|exact IHGiven]].
    + intros v r Lane Same. apply (load_arg a c lo l rc u Area BP v r false src x Lane Same).
      destruct src; [exact (proj1 H)|exact (proj1 H)|contradiction].
    + intros v r Lane Same. exact (load_lower a c lo l rc u Area BP v r src x lw Lane Same H).
Qed.

Definition loaded k z v := let u := set_reg S64 RAX z v in
  if is_single k then set_reg S32 RAX (get_reg S32 RAX u) u else u.

Lemma reload_value v top j k z g : cell c v top j z ->
  trace a c lo l (adapter_load k (AoMem (-32-8*j) "rbp") g) v (fun t => t = loaded k z v).
Proof.
  intro Read. unfold adapter_load,loaded.
  eapply trace_app with (mid:=fun t => t = set_reg S64 RAX z v).
  { eapply trace_move; [exact (fetch_word a c lo l v top j z "rax" RAX Read eq_refl)|reflexivity]. }
  intros t ->. destruct (is_single k); [|reflexivity].
  eapply trace_move; [eapply decoded_move with (i:=IMov S32 (SReg RAX) RAX);
    [auto|reflexivity|intros; discriminate|reflexivity]|reflexivity].
Qed.

Lemma loaded_word k src z v : fits_word (Wf k src) z -> get_reg S64 RAX (loaded k z v) = z.
Proof.
  intros (h & Kind & Fits). unfold loaded. destruct k; try discriminate;
    cbn [is_single]; try (rewrite get_set_reg_same by easy; exact Fits).
  change (wrap S32 z = z) in Fits. unfold get_reg. rewrite regs_set_reg_32,regs_set_reg_64.
  rewrite (wrap_narrower S32 S64),wrap_wrap,wrap_wider by (cbn; lia). exact Fits.
Qed.
End Loads.
