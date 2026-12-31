(** A fixed [[fast-generic-convention|adapter]] calls the same function at a private label.
    A variadic entry can instead use a different body when the public call owns no local objects. *)
From Backend Require Import Plan Layout.
From Backend Require BufferedBase BufferedFrame FixedAnchor FixedSender.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler SelectRep SelectRuntime SelectRetained SelectTerms.
From Backend Require BufferedOrigin RootKind PacketRoot SelectHomes PacketTransfer.
From Backend Require SelectContext.
Import ListNotations.
Lemma same w md os {rt} (a : addresses rt (output_lines os)) how c b u :
  BufferedBase.ready w md c -> BufferedBase.anchor w md os a how c b u ->
  local_objects (call_function c) = [] \/ call_function b = call_function c.
Proof.
  intros R A. unfold BufferedBase.anchor,BufferedFrame.anchor in A. destruct (PacketRoot.adapter c) eqn:Ad.
  - destruct (BufferedBase.cases _ _ _ R) as [G|(h & _ & site & xs & (_ & Non & _ ) & _)].
    + left. exact (proj1 (proj2 (proj2 (PacketRoot.Generic.initial_call _ _ _ G)))).
    + unfold PacketRoot.adapter in Ad. rewrite Non in Ad. discriminate.
  - right. destruct A as [(_ & (tag & need & words & res & pc & _ & Call & _) & _) _]. rewrite Call. reflexivity.
Qed.
