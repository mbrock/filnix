(** The variadic function has a public adapter and a private body.
    The loader must locate both and keep the body address readable
    when the adapter enters. *)
From Stdlib Require Import List ZArith Lia.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine.
From Backend Require ImageBuild Joint PacketWords.
From Backend Require Import JointFiles JointWorld JointBase.
From Backend Require JointLinks.
Import ListNotations.
Local Open Scope Z_scope.

(** The adapter and the body are both valid code addresses. Swapping
    them must fail even though the loader can still read both words. *)
Example swapped : PacketWords.check (raw true) V providers
  (set_bytes (write_at S64 (write_at S64 (bytes s) (33968+8) 32832) 34048 33328) s) = false.
Proof. vm_compute. reflexivity. Qed.

Lemma packet (available : bool) : Joint.PacketLoad (raw available) V providers locate relocate.
Proof.
  apply (PacketWords.sound _ _ _ s).
  - exact (ImageBuild.sound T 0 source lines points 4 accepted choose (runtime available)
      (fun _ _ => None) (sound available)).
  - vm_compute. reflexivity.
  - intros a I u m H. apply (JointLinks.word u m a H).
    change (In a [33968+16;33968+8;34048]) in I. destruct I as [<-|[<-|[<-|[]]]]; lia.
Qed.
