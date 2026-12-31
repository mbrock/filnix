(** The caller sends three words. The adapter narrows the first word
    to an integer and takes the second word as a pointer. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectFootprint Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64NativeHeap SelectRep SelectTerms SelectRuntime.
From Backend Require BufferEntry BufferedOrigin SelectGenericSend InitialCaps Joint.
From Backend Require Import MainFiles MainReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition site := mkCallSite (TAtom "entry") (CResult (TAtom "r") W) (fn_name main)
  [Arg L (Const argc);Arg P (Const 12288);Arg P (Const 12288)] [] JRetVoid.
Definition sent := [WInt argc;ptr;ptr].
Definition keep := plain (fun i => i = argv).
Definition writable := fun _ : oid => false.
Definition region0 := mkRegion argv 12304 Heap Live.
Lemma lower w v : home_lower w keep mem0 writable v 12288 (Obj argv).
Proof.
  left. left. split; [exact (RegionRoot mem0 writable argv region0 eq_refl)|right; exists argv; now split].
Qed.
Lemma cells w : BufferEntry.cells w (BufferedOrigin.with_arguments first sent) keep writable site (call_arguments first) None.
Proof.
  unfold BufferEntry.cells. do 4 (split; [vm_compute; repeat constructor|]).
  split.
  - split; [exists argc,0; vm_compute; repeat split|].
    split; [|split; [|exact I]].
    all: exists 12288,12288; split; [split; reflexivity|split; [reflexivity|apply lower]].
  - split; [repeat constructor; vm_compute; easy|repeat constructor; vm_compute; easy].
Qed.
Lemma words : Joint.words mem0 (call_arguments first).
Proof. intros p [E|[E|[]]]; [discriminate|injection E as <-]. exists region0. split; [reflexivity|discriminate]. Qed.
Lemma boundary w K ro ys ws : ~ BufferEntry.cells w (BufferedOrigin.with_arguments (shorter 16) sent) K ro site ys ws.
Proof. intros (_ & _ & _ & E & _). discriminate. Qed.
