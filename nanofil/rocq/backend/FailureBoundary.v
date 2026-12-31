(** A data return checks alignment before bounds. An ordinary access
    [[check]] tests bounds first, even for a misaligned pointer. The two
    rules therefore disagree at address 1 below a live object that
    starts at 16. The universal failure contract includes this state
    whether or not a compiled program can reach it. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Machine Amd64Procedure Amd64ProcedureLoop Amd64NativeHeap SelectFootprint SelectRep.
From Backend Require PacketImage PacketHeap PacketRoot RootFixture ProviderDelivery.
Import ListNotations.
Local Open Scope Z_scope.
Definition v := mkMachine (fun r => match r with RDI => 1 | RSI => 16 | _ => 0 end)
  (fun _ => false) (fun x => if x <? 16 then PacketImage.grant x else 0) (fun _ => true).
Definition m := mkMem (fun _ => 0) [PacketHeap.obj] (fun _ => CNone) (fun _ => None).
Lemma data : FileCall.data_failure v (Semantics.Trap Misaligned) m.
Proof.
  exists (plain (fun _ => True)),(fun _ => true),(fun _ => 0),(Ro PacketHeap.id),Misaligned. split.
  - apply PacketHeap.blank_heap; try reflexivity.
    + intros k i Bad. contradiction.
    + split; [reflexivity|intros; repeat split].
    + intros x X. reflexivity.
    + intros x X. cbn [v mkMachine bytes]. rewrite (proj2 (Z.ltb_lt x 16) ltac:(lia)). reflexivity.
    + intros x X. cbn [v mkMachine bytes]. rewrite (proj2 (Z.ltb_ge x 16) ltac:(lia)). reflexivity.
  - split; [|split; reflexivity]. left. left. split.
    + exact (RegionRoot m (fun _ => true) PacketHeap.id PacketHeap.obj eq_refl).
    + right. exists PacketHeap.id. now split.
Qed.
Lemma ordinary : ~ SelectRep.result AccessFailure v (Semantics.Trap Misaligned) m.
Proof.
  intros (K & ro & arrays & Heap & cap & n & r & al & Lower & Check & Bad).
  destruct cap; try discriminate.
  all: unfold access_res,cap_access_res in Bad; destruct (object_region _ _) as [obj|] eqn:Found; [|discriminate];
    destruct (PacketHeap.only _ _ Found) as [-> ->]; discriminate.
Qed.

(** A variadic adapter accepts ordinary access failures. Requiring it
    to accept every data return failure would change its contract. *)
Theorem impossible E w ge : ~ FileCall.accepts_failure (ProviderDelivery.result E w ge).
Proof.
  intro All. destruct (All RootFixture.c v _ m (or_intror data)) as [Exit _].
  unfold PacketRoot.result in Exit. change (PacketRoot.adapter RootFixture.c) with true in Exit.
  exact (ordinary Exit).
Qed.
Print Assumptions impossible.
