(** The loader must distinguish a runtime helper from a call into
    another file. Only the call to the variadic leaf can reach the
    second file in this [[fast-generic-convention|packet]] example. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout Amd64Flow Amd64File Amd64Machine Amd64ProcedureLoop
  SelectCrossEdge FunctionImage PacketFixture PacketImage PacketHeap PacketPlacement PacketLinks
  PacketFirst PacketIR PacketCuts ImageSafety.
From Backend Require PacketAsk.
Import ListNotations.
Local Open Scope string_scope.

Lemma services : direct_services pair locate (ImageViews.constant shared).
Proof.
  intros i l nm A Member Local Form.
  assert (Check : forallb (fun x => match local_call (code A) x,helper_form x with
    | None, Ins "call" None [OPlt (LSym s)] => match symbol_address (rt A) s with
      | Some y => match locate y with None => true | Some _ =>
        if Fin.eq_dec i src then String.eqb s "pizlonated_leaf" else false end
      | None => true end
    | _,_ => true end) (code A) = true).
  { unfold A. destruct (either_file i) as [->| ->]; vm_compute; reflexivity. }
  apply forallb_forall with (x:=l) in Check; [|exact Member]. rewrite Local, Form in Check.
  cbn [ins0 plt] in Check.
  destruct (symbol_address (rt A) nm) as [y|] eqn:Sym; [|left; congruence].
  destruct (locate y) as [[j q]|] eqn:Found; [|left; congruence].
  destruct (Fin.eq_dec i src) as [->|]; [|discriminate]. apply String.eqb_eq in Check. subst nm.
  right. exists dst,PacketStates.r,name. split; [reflexivity|]. split; [exact (proj1 (proj2 PacketAsk.packet_entry))|].
  left. exists 41040%Z. split; [left; exact PacketLinks.outside|]. repeat split.
Qed.
