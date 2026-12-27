(** An ordinary pointer store may call two runtime helpers.
    After them, the store reloads the destination from its
    assigned home and its [[root]] in the frame. We prove that
    the instructions before the reload preserve both words,
    provided that the helpers leave them available on return. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Frame Amd64Flight
  Amd64Procedure Amd64LoopPointerPath Amd64AllocatedHome Amd64Callee
  Amd64Ensure Amd64Barrier Amd64StoreEffects.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The destination after a helper returns

    We need the destination address in its home register or
    spill and its lower bound in the root slot. The helper
    can change other frame slots and scratch registers. *)

Definition rooted rc p a base s :=
  frame_placed (rc_cx rc) s /\ allocated_pointer rc s p a base.

Definition keeps_destination rt (active : line -> machine -> Prop) rc p a base :=
  forall name call ret,
    (name = ensure_helper \/ name = barrier_helper) ->
    call_helper rt name call = Some ret ->
    active (ins0 "call" [plt name]) call ->
    rooted rc p a base call -> rooted rc p a base ret.

Local Lemma helper_step rt active rc p a base name :
  keeps_destination rt active rc p a base ->
  (name = ensure_helper \/ name = barrier_helper) ->
  carries rt active (rooted rc p a base) (ins0 "call" [plt name]).
Proof.
  intros Keep Kind h s action t.
  assert (Other : name <> "filc_optimized_access_check_fail") by (destruct Kind as [-> | ->]; discriminate).
  rewrite procedure_helper by exact Other.
  destruct (call_helper _ _ _) eqn:Call; [|discriminate].
  injection 1 as _ <-. exact (Keep _ _ _ Kind Call).
Qed.

Local Lemma same_homes rc p a base s t :
  mapped t = mapped s -> regs t RBP = regs s RBP -> bytes t = bytes s ->
  (forall r, regs t (home_register r) = regs s (home_register r)) ->
  rooted rc p a base s -> rooted rc p a base t.
Proof.
  intros Map BP B Reg [Frame Pair]. split.
  - eapply frame_placed_preserved; eassumption.
  - eapply pointer_transfer; [intros; apply Reg| |exact Pair].
    intros. unfold slot_address. now rewrite B, BP.
Qed.

(** The store saves the shadow array in its own frame slot.
    This is the one write we have to separate from the
    destination before the reload. *)
Local Lemma save_array rt active rc p a base :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> away_from_flight cx p KAux ->
  Forall (carries rt active (rooted rc p a base)) (slot_store cx "rdx" KAux).
Proof.
  intros cx Layout Fits [Addr Lower]. unfold slot_store, with_slot.
  destruct (slot cx KAux) as [off|] eqn:Slot; constructor; [|constructor| |constructor].
  - intros h s action t Step _ [Frame Pair].
    pose proof (slot_store_word cx s KAux off "rdx" RDX (fun _ => h)
      Layout Fits Frame Slot eq_refl) as Save.
    unfold slot_store, with_slot in Save. rewrite Slot in Save.
    cbn [run_check] in Save.
    destruct (check_step h _ s) as [[[dst|] v]|] eqn:Store; try discriminate.
    injection Save as ->. cbn [procedure_step ins] in Step. unfold flow_step in Step.
    rewrite Store in Step. injection Step as _ <-. split; [exact Frame|].
    apply (pointer_transfer rc s); [reflexivity| |exact Pair].
    intros k i Which Place. cbn [set_bytes bytes].
    apply (read_other_slot cx s KAux k off i _ _ Layout Slot Place).
    fold cx in Place. destruct Which as [-> | ->]; congruence.
  - intros h s action t. discriminate.
Qed.

Local Lemma read_slot rt active rc p a base key dst g :
  sized_register S64 (reg dst) = Some g ->
  g <> RBP -> (forall r, g <> home_register r) ->
  Forall (carries rt active (rooted rc p a base)) (slot_load (rc_cx rc) key dst).
Proof.
  intros Reg BP Home. unfold slot_load, with_slot.
  destruct (slot _ key); constructor; [|constructor| |constructor].
  - intros h s action t Step _. cbn [procedure_step ins] in Step.
    unfold flow_step in Step. cbn [check_step extra_step ins mem reg] in Step.
    change (decode_line _) with (decode_move S64 (mem (- z) "rbp") (reg dst)) in Step.
    unfold decode_move in Step. rewrite Reg in Step.
    change (memory_operand (reg dst)) with (@None address) in Step.
    destruct (memory_operand _); [|discriminate].
    cbn [step] in Step. destruct (accessible _ _ _) in Step; [|discriminate].
    injection Step as _ <-. apply same_homes; try reflexivity.
    + apply regs_set_reg_other. congruence.
    + intro r. apply regs_set_reg_other. specialize (Home r). congruence.
  - intros h s action t. discriminate.
Qed.

Local Lemma read_lower rt active rc p a base v :
  Forall (carries rt active (rooted rc p a base)) (lower_load (rc_cx rc) v "rsi").
Proof.
  destruct v as [n|n|n].
  - apply (read_slot _ _ _ _ _ _ _ _ RSI); [reflexivity|discriminate|].
    intros []; discriminate.
  - constructor; [|constructor]. intros h s action t Step _.
    injection Step as _ <-. apply same_homes; try reflexivity. intros []; reflexivity.
  - constructor; [|constructor]. intros h s action t. discriminate.
Qed.

(** ## The prefix that can branch

    The fast paths skip one or both calls. For each instruction
    in the prefix, we show that a successful step preserves the
    destination. This includes the taken and untaken branches. *)

Lemma prepare_preserves rt active rc b index v p a base :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> away_from_flight cx p KAux ->
  keeps_destination rt active rc p a base ->
  Forall (carries rt active (rooted rc p a base)) (prepare_lines cx b index v p).
Proof.
  intros cx Layout Fits Apart Keep. unfold prepare_lines, pointer_store_effect, aux_of_lower.
  repeat rewrite Forall_app. repeat split.
  all: try solve [apply read_lower | apply save_array; assumption |
                  apply (read_slot _ _ _ _ _ _ _ _ RDI); [reflexivity|discriminate|intros []; discriminate]].
  all: repeat first [apply Forall_cons | apply Forall_nil].
  all: try solve [apply helper_step; [exact Keep|left; reflexivity] |
                  apply helper_step; [exact Keep|right; reflexivity]].
  all: intros h s action t Step _.
  all: try solve [injection Step as _ <-; apply same_homes; try reflexivity; intros []; reflexivity].
  - cbn [procedure_step ins] in Step. unfold flow_step in Step.
    cbn [check_step extra_step ins mem reg] in Step.
    change (decode_line _) with (Some (ILoad S64 (mkAddress RCX (-8)) RDX)) in Step.
    cbn [step] in Step. destruct (accessible _ _ _) in Step; [|discriminate].
    injection Step as _ <-. apply same_homes; try reflexivity. intros []; reflexivity.
  - change (match symbolic_address rt marking_symbol "rax" s with
            | Some (dst,v',[]) => Some (Continue dst,v')
            | _ => None end = Some (action,t)) in Step.
    unfold symbolic_address in Step. destruct (symbol_address _ _) in Step; [|discriminate].
    injection Step as _ <-. apply same_homes; try reflexivity. intros []; reflexivity.
  - set (q := effective_address (mkAddress RAX 0) s).
    cbn [procedure_step ins] in Step.
    change (flow_step _ _ _ _) with
      (if accessible S32 q s then Some (@None string,set_flags h
        (binary_flags BCmp S32 (read_at S32 (bytes s) q) 0) s,@nil (string * machine))
       else None) in Step.
    destruct (accessible _ _ _) in Step; [|discriminate].
    injection Step as _ <-. apply same_homes; reflexivity.
Qed.
