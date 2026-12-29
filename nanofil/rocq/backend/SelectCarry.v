(** A [[flight]] moves the original [[lower]] word even when its new
    address points outside the object. If the two roots already share
    a slot, the compiler leaves that word in place. Otherwise it uses
    RCX so a pending address in RAX survives the copy. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome
  Amd64StaticUsesLines Amd64File Located LocatedAllocation Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectDriver SelectInv SelectLet SelectCompare SelectALU SelectSpill SelectStack SelectOffset.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition carry_lines rc n d :=
  if shared_lower (rc_cx rc) (LowerOf (Tmp n)) d then [] else
  rlower_load rc (Tmp n) "rcx" ++ slot_store (rc_cx rc) "rcx" (KLower (KTmp d)).

Lemma slot_still rc s u v off : mapped v = mapped u -> slot_ok rc s u off -> slot_ok rc s v off.
Proof. intros Map Slot. destruct Slot. constructor; try assumption. unfold accessible. now rewrite Map. Qed.

Record carried s u v dest : Prop := {
  carry_map : mapped v = mapped u;
  carry_bytes : local_bytes s u v;
  carry_regs : forall r, r <> RCX -> get_reg S64 r v = get_reg S64 r u;
  carry_slots : forall off, off <> dest -> off mod 8 = 0 -> contents s v off = contents s u off
}.

Lemma carry_trace {rt code} (a : addresses rt code) c lo l pm rc s st u n d from dest cap :
  within c s -> body pm rc s st u ->
  slot (rc_cx rc) (KLower (KTmp n)) = Some from -> slot (rc_cx rc) (KLower (KTmp d)) = Some dest ->
  slot_ok rc s u from -> slot_ok rc s u dest -> st (HSlot from) = CCap cap ->
  encodes (CCap cap) (contents s u from) ->
  exists mid v, trace a c lo l (carry_lines rc n d) u (eq v) /\
    changes st mid (HSlot dest) /\ mid (HSlot dest) = CCap cap /\
    body pm rc s mid v /\ carried s u v dest /\ contents s v dest = contents s u from.
Proof.
  intros Bounds Body Src Dst From Dest Cell Root. unfold carry_lines.
  destruct (shared_lower _ _ _) eqn:Share.
  - unfold shared_lower in Share. rewrite Src,Dst in Share. apply andb_true_iff in Share as [_ E].
    apply Z.eqb_eq in E. subst dest. exists st,u. split; [reflexivity|]. split; [intros h _; reflexivity|].
    split; [exact Cell|]. split; [exact Body|]. split; [constructor; intros; try reflexivity; intros p _; reflexivity|reflexivity].
  - pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
    pose proof (reload a c lo l s Bounds rc u from false "rcx" "ecx" RCX From BP eq_refl eq_refl) as Load.
    assert (Wide : wrap S64 (contents s u from) = contents s u from) by (apply wrap_small, read_at_range).
    cbn [width class_suffix] in Load. rewrite Wide in Load.
    set (t := set_reg S64 RCX (contents s u from) u) in *.
    pose proof (save_slot a c lo l s Bounds rc t dest "rcx" RCX eq_refl (slot_still rc s u t dest eq_refl Dest) BP) as Store.
    assert (Value : get_reg S64 RCX t = contents s u from) by (unfold t; rewrite get_set_reg_same by easy; exact Wide).
    rewrite Value in Store.
    destruct (replace_cell st (HSlot dest) (CCap cap)) as (mid & Other & New).
    exists mid,(set_bytes (write_at S64 (bytes t) (at_slot s dest) (contents s u from)) t).
    split.
    + cbn [rlower_load lower_load]. unfold slot_load,slot_store,with_slot. rewrite Src,Dst.
      eapply trace_app with (mid:=eq t); [eapply trace_move; [exact Load|reflexivity]|].
      intros v <-. eapply trace_move; [exact Store|reflexivity].
    + split; [exact Other|]. split; [exact New|]. split.
      * eapply spill; [apply scratch_body; [exact Body|auto]|exact Other| |exact (slot_range _ _ _ _ Dest)|
          exact (slot_align _ _ _ _ Dest)|exact (slot_clear _ _ _ _ Dest)]. now rewrite New,Wide.
      * split; [constructor|].
        -- reflexivity.
        -- exact (private_slot _ _ _ _ (contents s u from) Dest (body_frame _ _ _ _ _ Body)).
        -- intros r Ne. exact (get_set_reg_other S64 S64 RCX r (contents s u from) u Ne).
        -- intros off Ne Slot. exact (spill_other s t dest _ off Ne Slot (slot_align _ _ _ _ Dest)).
        -- unfold contents. cbn [set_bytes bytes]. now rewrite read_write_at_same.
Qed.

Definition avoids dest src := match src with FromSlot off => negb (off =? dest) | _ => true end.

Lemma carry_input rc s c m u v dest src : carried s u v dest -> avoids dest src = true ->
  get_reg S64 RBP u = stack s - 8 -> allowed rc c m u S64 src ->
  allowed rc c m v S64 src /\ read_input S64 src v = read_input S64 src u.
Proof.
  intros [Map _ Reg Slots] Diff BP Access. destruct src as [r|off|n]; [split; [exact I|apply Reg; destruct r; discriminate]| |auto].
  destruct Access as (entry & [Bounds Slot] & Addr & _). unfold at_slot in Addr.
  split.
  - exists entry. apply slot_accessible; [exact Bounds|now apply slot_still with u|]. rewrite Reg by discriminate. lia.
  - cbn [read_input]. rewrite Reg by discriminate. rewrite BP.
    apply negb_true_iff,Z.eqb_neq in Diff. exact (Slots off Diff (slot_align _ _ _ _ Slot)).
Qed.

(** A register destination lets the processor copy the root first.
    A spilled destination needs RAX until the final store, so the
    processor computes the address first in that case. Both orders
    leave the same two words in the destination homes. *)
Lemma pair_trace md {rt code} (a : addresses rt code) c l f pl rc s st u n d from dest cap t x y p q
    locals cs b rest j m fuel :
  let lo := layout_of md in let pm := lo_place lo f in
  let dst := nm_find d (rc_reg rc) in let z := adjust_result t (read_input S64 p u) (read_input S64 q u) in
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  within c s -> body pm rc s st u -> output_home pm rc s u d -> pm_home pm d <> HSlot dest ->
  slot (rc_cx rc) (KLower (KTmp n)) = Some from -> slot (rc_cx rc) (KLower (KTmp d)) = Some dest ->
  slot_ok rc s u from -> slot_ok rc s u dest -> st (HSlot from) = CCap cap ->
  encodes (CCap cap) (contents s u from) ->
  locate rc (flight_arg_val x) = Some p -> locate rc (flight_arg_val y) = Some q ->
  allowed rc c (lc_mem l) u S64 p -> allowed rc c (lc_mem l) u S64 q ->
  avoids dest p = true -> avoids dest q = true -> offset_ok rc t x y dst p q = true ->
  trace a c lo l (rflight_lines rc d (adjust_op t) (adjust_args t x y) (LowerOf (Tmp n))) u
    (fun v => exists mid last, changes st mid (HSlot dest) /\ mid (HSlot dest) = CCap cap /\
      changes mid last (pm_home pm d) /\ last (pm_home pm d) = CWord (WInt z) /\
      active md s (cursor f last locals cs b rest j m fuel) v /\ mapped v = mapped u /\
      local_bytes s u v /\ contents s v dest = contents s u from /\
      forall e, e <> dest -> e mod 8 = 0 -> HSlot e <> pm_home pm d -> contents s v e = contents s u e).
Proof.
  intros lo pm dst z Plan Ctx Bounds Body Out Sep Src Dst From Dest Cell Root X Y A B Px Qy Ok.
  assert (Range : wrap S64 z = z) by (unfold z; destruct t; cbn [adjust_result]; first [apply wrap_wrap|apply input_range]).
  unfold output_home in Out. unfold rflight_lines. fold dst in Out |- *.
  destruct dst as [r|].
  - destruct Out as [Home Saved].
    destruct (carry_trace a c lo l pm rc s st u n d from dest cap Bounds Body Src Dst From Dest Cell Root)
      as (mid & w & Run & Other & New & Rep & Carry & Lower).
    eapply trace_app; [exact Run|]. intros v <-.
    pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
    destruct (carry_input _ _ _ _ _ _ _ _ Carry Px BP A) as [A' Left].
    destruct (carry_input _ _ _ _ _ _ _ _ Carry Qy BP B) as [B' Right].
    pose proof (offset_trace a c lo l rc t x y (Some r) p q w X Y A' B' Ok) as Calc.
    rewrite Left,Right in Calc. fold z in Calc.
    rewrite <- (app_nil_r (rflight_addr_into _ _ _ _ _)). eapply trace_app; [exact Calc|]. intros v Done.
    destruct (replace_cell mid (HReg r) (CWord (WInt z))) as (last & Keep & Word).
    exists mid,last. rewrite Home. split; [exact Other|]. split; [exact New|]. split; [exact Keep|]. split; [exact Word|].
    split.
    + eapply replace_machine; [exact Done|exact Range|]. exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
      exact (register_write pm rc s mid w last r z Rep Keep ltac:(now rewrite Word,Range) Saved).
    + destruct Done as [[Bytes [Map _]] _]. destruct Carry as [Map' Private _ Slots].
      split; [congruence|]. split; [intros addr Outside; rewrite Bytes; now apply Private|].
      split; [unfold contents; now rewrite Bytes|].
      intros e Ne Al _. unfold contents. rewrite Bytes. now apply Slots.
  - destruct Out as (off & Slot & Home & Good).
    eapply trace_app; [exact (offset_trace a c lo l rc t x y None p q u X Y A B Ok)|].
    intros w [Keep Value]. fold z in Value. pose proof (preserve_body _ _ _ _ _ _ Keep Body) as Before.
    destruct Keep as [Bytes [Map Reg]].
    assert (Read : contents s w from = contents s u from) by (unfold contents; now rewrite Bytes).
    destruct (carry_trace a c lo l pm rc s st w n d from dest cap Bounds Before Src Dst
      (slot_still _ _ _ _ _ Map From) (slot_still _ _ _ _ _ Map Dest) Cell ltac:(now rewrite Read))
      as (mid & v & Run & Other & New & Rep & Carry & Lower).
    eapply trace_app; [exact Run|]. intros v' <-.
    destruct Carry as [Map' Private Reg' Slots].
    pose proof (slot_still rc s u v off (eq_trans Map' Map) Good) as Valid.
    pose proof (save_slot a c lo l s Bounds rc v off "rax" RAX eq_refl Valid (proj1 (body_frame _ _ _ _ _ Rep))) as Store.
    cbn [target_reg] in Value. rewrite Reg',Value in Store by discriminate. unfold slot_store,with_slot. rewrite Slot.
    eapply trace_move; [exact Store|].
    destruct (replace_cell mid (HSlot off) (CWord (WInt z))) as (last & Change & Word).
    exists mid,last. rewrite Home. split; [exact Other|]. split; [exact New|]. split; [exact Change|]. split; [exact Word|].
    split.
    + exists pl,rc. split; [exact Plan|]. split; [exact Ctx|].
      apply (spill pm rc s mid v last off z); [exact Rep|exact Change|now rewrite Word,Range|exact (slot_range _ _ _ _ Good)|
        exact (slot_align _ _ _ _ Good)|exact (slot_clear _ _ _ _ Good)].
    + split; [exact (eq_trans Map' Map)|]. split.
      * intros addr Outside. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)) in Outside.
        rewrite (private_slot _ _ _ _ z Valid (body_frame _ _ _ _ _ Rep) addr), (Private addr),Bytes;
          try reflexivity; rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Rep)) || rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Before)); assumption.
      * split.
        -- rewrite (spill_other s v off z dest ltac:(congruence) (slot_align _ _ _ _ Dest) (slot_align _ _ _ _ Good)).
           exact (eq_trans Lower Read).
        -- intros e Ne Al Diff. rewrite (spill_other s v off z e ltac:(congruence) Al (slot_align _ _ _ _ Good)).
           rewrite Slots by assumption. unfold contents. now rewrite Bytes.
Qed.
