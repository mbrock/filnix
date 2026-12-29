(** A [[flight]] reads integer operands and pointer addresses through
    the same registers and spill slots. The pointer that supplies its
    [[capability]] need not supply the address. We read that pointer
    separately, before the destination can overwrite either operand. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AllocatedHome Amd64StaticUsesLines Amd64File
  Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectFragment SelectMoves
  SelectDriver SelectInv SelectLet SelectCompare SelectSpill SelectOffset SelectCarry SelectLoadForm SelectLoad.
From Backend Require Amd64EmitFusion.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition arg_ok item arg := match flight_arg_val arg with
  | Tmp n => kept item n && temp item n (match arg with FAddress _ => P | FValue _ => L end)
  | Const _ => true | _ => false end.

Definition operand_reads pm st i := forall n k, In n (Validate.inst_uses i) -> In (n,k) (pm_temps pm) ->
  exists v, lookup n (view pm st) = Some v /\ read_temp pm st n k = Some v /\ word_at_class k v = Some v.
Definition frame_slots pm rc s u := forall n k off, In (n,k) (pm_temps pm) -> occupies pm n k (HSlot off) ->
  slot_ok rc s u off.

Section Inputs.
Context (item : plan_item) (c : function_call) (s u : machine) (st : store) (i : inst).
Let rc := context item.
Let pm := allocated_placement (fn item) (lowered item) rc.
Context (Bounds : within c s) (Rep : body pm rc s st u) (Free : frame_slots pm rc s u)
  (Reads : operand_reads pm st i).

Lemma flight_bits m n k src : kept item n = true -> temp item n k = true ->
  locate rc (Tmp n) = Some src -> allowed rc c m u S64 src /\ encodes (st (pm_home pm n)) (read_input S64 src u).
Proof.
  intros Kept Kind Loc. pose proof (temp_member _ _ _ Kind) as Member.
  unfold locate in Loc. cbn [pm allocated_placement pm_home]. unfold temp_home. fold (kept item n). rewrite Kept.
  unfold key_pm_loc. destruct (nm_find n _) as [r|] eqn:Reg.
  - injection Loc as <-. split; [exact I|]. refine (proj2 (body_homes _ _ _ _ _ Rep n k (HReg r) Member (or_introl _))).
    cbn [pm allocated_placement pm_home]. unfold temp_home,key_pm_loc. fold (kept item n). now rewrite Kept,Reg.
  - destruct (slot _ _) as [off|] eqn:Slot; [|discriminate]. injection Loc as <-.
    assert (Home : pm_home pm n = HSlot off).
    { cbn [pm allocated_placement pm_home]. unfold temp_home,key_pm_loc. fold (kept item n). now rewrite Kept,Reg,Slot. }
    pose proof (proj1 (body_frame _ _ _ _ _ Rep)) as BP. split.
    + exists s. exact (slot_accessible _ _ _ _ _ _ _ _ Bounds (Free n k off Member (or_introl (eq_sym Home))) BP).
    + cbn [read_input]. rewrite BP. destruct (body_homes _ _ _ _ _ Rep n k (HSlot off) Member (or_introl (eq_sym Home))) as (_ & _ & _ & Bits).
      exact Bits.
Qed.

Lemma flight_value ge m arg src : arg_ok item arg = true -> locate rc (flight_arg_val arg) = Some src ->
  (forall n, flight_arg_val arg = Tmp n -> In n (Validate.inst_uses i)) ->
  allowed rc c m u S64 src /\ flight_arg_x ge (view pm st) arg = Some (WInt (read_input S64 src u)).
Proof.
  destruct arg as [[n|z|]|[n|z|]]; cbn [arg_ok flight_arg_val]; intros Ok Loc Use; try discriminate.
  all: try solve [injection Loc as <-; split; [exact I|first [reflexivity|
    change (Some (WInt (wrap S64 (wrap S64 z))) = Some (WInt (wrap S64 z))); now rewrite wrap_wrap]]].
  all: apply andb_true_iff in Ok as [Kept Kind];
    destruct (flight_bits m n _ _ Kept Kind Loc) as [Access Bits]; split; [exact Access|];
    destruct (Reads n _ (Use _ eq_refl) (temp_member _ _ _ Kind)) as (v & Lookup & Read & Canon);
    unfold flight_arg_x,value_x; rewrite Lookup; unfold read_temp in Read;
    destruct (st (pm_home pm n)) as [[x| |]| |]; try discriminate; try contradiction;
    try (match type of Read with context [match ?v with _ => _ end] => destruct v; try discriminate end); injection Read as <-;
    change (read_input S64 src u = x) in Bits; subst x;
    change (Some (WInt (wrap S64 (read_input S64 src u))) = Some (WInt (read_input S64 src u))); now rewrite input_range.
Qed.

Lemma donor ge n from : kept item n = true -> temp item n P = true ->
  slot (rc_cx rc) (KLower (KTmp n)) = Some from -> In n (Validate.inst_uses i) ->
  exists cap, flight_cap ge (view pm st) (LowerOf (Tmp n)) = Some cap /\
    pm_lower pm n = HSlot from /\ slot_ok rc s u from /\ st (HSlot from) = CCap cap /\
    encodes (CCap cap) (contents s u from).
Proof.
  intros Kept Kind Slot Use. pose proof (temp_member _ _ _ Kind) as Member.
  assert (Home : pm_lower pm n = HSlot from).
  { cbn [pm allocated_placement pm_lower]. unfold lower_home. fold (kept item n). now rewrite Kept,Slot. }
  destruct (Reads n P Use Member) as (v & Lookup & Read & _).
  destruct (body_homes _ _ _ _ _ Rep n P (HSlot from) Member (or_intror (conj eq_refl (eq_sym Home)))) as (_ & _ & _ & Bits).
  unfold read_temp in Read. rewrite Home in Read. destruct (st (pm_home pm n)) as [[addr| |]| |]; try discriminate.
  destruct (st (HSlot from)) as [| |cap] eqn:Root; try discriminate. injection Read as <-.
  exists cap. split; [unfold flight_cap,value_x; now rewrite Lookup|]. split; [exact Home|].
  split; [exact (Free n P from Member (or_intror (conj eq_refl (eq_sym Home))))|auto].
Qed.
End Inputs.
