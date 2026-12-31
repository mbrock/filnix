(** The [[fast-generic-convention|adapter]] writes its result over the incoming packet. The
    collector must still find the caller's roots after that write. *)
From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome Amd64Procedure Amd64File
  Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated SelectRep SelectTerms SelectStack SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectMap SelectMapKeep SelectMapChain SelectMapOuter SelectMapLocal SelectMapStack
  SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety SelectFile SelectAdapterExit SelectRelease
  SelectAdapterResume SelectRouting PacketBodyCut.
From Backend Require SelectInv PacketRoot ColdOrigin.
Import ListNotations.
Local Open Scope Z_scope.

Section Tail.
Context (w : world) (md : Syntax.module) (c : function_call) (l : lconfig) (v : machine)
  (K : SelectFootprint.tracked) (ro : oid -> bool) (arr : oid -> Z).
Let s := call_machine c.
Let m := lc_mem l.
Let r := fn_ret (call_function c).
Let drop := PacketRoot.drop (call_function c).
Hypothesis Ready : PacketRoot.Generic.ready w md c.
Hypothesis Heap : retained_on w md c l v K ro arr.
Hypothesis Pages : mapped_slots w s K m v.
Hypothesis Top : top_link s v = top_link s s.

Lemma maps t : mapped t = mapped v -> (forall x, ~ cc s x -> bytes t x = bytes v x) ->
  SelectFramed.restored c (caller_pc s) t -> metadata_kept w v t -> retained_on w md c l t K ro arr ->
  SelectInv.callers_linked w s s v -> SelectInv.callers_linked w s s t /\ context_slots w s K m t (stack t).
Proof.
  intros Map Same (_ & SP & _ & _ & Head) Meta Kept Links. fold s in SP,Head.
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry w md c) (or_intror Ready))) as P.
  destruct (entry_frames _ _ _ P) as [D Roots].
  pose proof (proj1 (proj1 (proj1 (import_map _ _ _ _) Roots))) as Start.
  assert (Shape : forall u, retained_on w md c l u K ro arr -> mapped u = mapped v ->
    scan_shape w u (tls s) (stack s+8) (top_link s s) (word_at u (top_link s s+8))).
  { intros u H M. refine (proj1 (outer_shape _ _ _ Start (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ H)) _
      (metadata_at _ _ _ _ _ _ _ _ H))). unfold outer_mapped. rewrite M. exact (proj1 Pages). }
  pose proof (Shape v Heap eq_refl) as Old. split.
  - refine (SelectInv.keep_nodes_metadata w c s v t Meta Links _). intros p o x Node X.
    destruct (proj2 Old _ _ Node) as (_ & _ & _ & [[_ Away] _] & _). now apply Same, Away.
  - unfold context_slots. rewrite Head. pose proof Pages as Slots. unfold mapped_slots in Slots. rewrite Top in Slots.
    split.
    + eapply lower_floor; [|exact (Shape t Kept Map)]. rewrite SP. unfold wrap at 1. apply Z.mod_le.
      * pose proof (get_reg_range S64 RSP s). unfold stack. lia.
      * vm_compute. reflexivity.
    + split.
      * exact (saved_map w K m s v t (conj Old (proj1 (proj2 Slots))) Meta (fun x _ _ => Same x)).
      * exact (private_aux w K m s v t _ _ (Z.le_refl _) Old (proj2 (proj2 Slots)) Meta Map (fun x _ _ => Same x)).
Qed.
End Tail.
Print Assumptions maps.
