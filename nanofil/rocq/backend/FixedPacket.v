(** A fixed body receives pointer addresses and their [[lower]] bounds
    in separate words. We show that the adapter puts each pair where
    the fast entry expects it, even when it spills to the stack. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64ProcedureLoop Amd64AllocatedHome Amd64File Gimso SelectRep SelectStack
  SelectPacket SelectWire SelectInstall SelectHomes SelectEntry SelectGenericRead Amd64AuditWorld
  LocatedAllocation SelectGenericStack SelectRuntime.
From Backend Require SelectRetained SelectGenericWords SelectMixedWire SelectMixedCaller LocatedCuts.
Import ListNotations.
Local Open Scope Z_scope.

(** The adapter calls the public fast label. Its incoming arguments are
    still in the public locations, even if the body has a private shim. *)
Lemma receive w md f ys m K ro s zs u pc label :
  let t := push_address u pc in
  validated md -> In (IFunc f) md -> variadic_func f = false ->
  receipt (home_lower w K m ro s) (fn_params f) ys zs u -> 8 <= stack u ->
  metadata_kept w s t -> public_packet w (mkFunctionCall label f ys m t) K ro.
Proof.
  intros t Valid Member Fixed (Given & Fits & Packet) Low Meta.
  assert (Unique : forall x k, In (k,x) (fn_params f) -> In (P,x) (fn_params f) -> k = P).
  { intros x k A B. apply (LocatedCuts.unique_class _ x k P (valid_function_temps _ _ Valid Member));
      unfold function_temps,Abi.body_params; rewrite Fixed; apply in_or_app; left; apply in_map_iff.
    - now exists (k,x).
    - now exists (P,x). }
  set (pub := Amd64AuditWorld.World t m ro (fun _ => CNone)).
  set (ws := SelectGenericWords.params 0 (fn_params f)) in *.
  assert (Sent : SelectMixedWire.packet ws zs (initial pub) (sp pub+8)).
  { change (sp pub) with (stack (push_address u pc)). rewrite pushed_stack by assumption.
    replace (stack u-8+8) with (stack u) by ring. eapply SelectMixedWire.packet_change; [exact Packet| |reflexivity|].
    - intros r Hit. unfold pub,t,push_address. cbn [initial]. rewrite get_set_reg_other;
        [reflexivity|destruct Hit as [<-|[<-|[<-|[<-|[]]]]]; discriminate].
    - intros q Q _. unfold pub,t,push_address. cbn [initial bytes set_reg set_bytes].
      rewrite wrap_small by (pose proof (get_reg_range S64 RSP u); unfold stack in *; lia).
      apply write_bytes_outside. right. change (stack u - 8 + 8 <= q). lia. }
  pose proof (SelectMixedCaller.received pub ws zs Fits _ (proj1 (proj2 (SelectMixedWire.wire_layout ws))) Sent) as Read.
  assert (Layout : inputs f = SelectMixedWire.locations ws).
  { unfold inputs,SelectMixedWire.locations,typed_locations. now rewrite (SelectGenericWords.classes _ 0). }
  rewrite <- Layout in Read.
  assert (Pair : paired_at pub (home_lower w K m ro s) (fn_params f) [] (args_of f) (bindings f ys)).
  { unfold args_of,bindings. replace (inputs f) with (map (direct_location false) (inputs f)).
    - eapply bind_packet with (i:=0); [exact Given|apply incl_refl|exact Unique|exact Read|now intros n].
    - apply map_id. }
  change (paired pub (fun low cap => exists lw, incoming pub low = Some lw /\ home_lower w K m ro t lw cap)
    (args_of f) (bindings f ys)).
  intro n. specialize (Pair n). destruct (lookup n (args_of f)) as [[k l|a low]|],
    (lookup n (bindings f ys)) as [[z|p|d]|]; try contradiction; try exact I.
  all: try solve [destruct k; exact (proj2 Pair)].
  destruct Pair as (_ & Addr & lw & Word & Root). split; [exact Addr|]. exists lw. split; [exact Word|].
  eapply SelectRetained.home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
Qed.
