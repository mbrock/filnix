(** The interpreter needs all the arguments at once, but the processor
    loads them one at a time. We compute the final register values in
    advance and leave the condition flags unspecified. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64AuditWorld Amd64File
  SelectRep SelectStack SelectPacket SelectOutgoing SelectSpill SelectSnapshotLoad
  SelectGenericWords SelectSnapshotBank SelectSnapshotReceive.
Import ListNotations.
Local Open Scope Z_scope.

Lemma outcome {rt code} (a : addresses rt code) c lo l lines s post :
  trace a c lo l lines s post -> exists t, post t.
Proof.
  revert s. induction lines as [|[| |op suf args|] lines IH]; intros u Run; try contradiction.
  - now exists u.
  - destruct (proj2 Run (fun _ => false) O) as (v & _ & More). now apply (IH v).
Qed.

Lemma filled rs ws zs s : length ws = length zs -> scratch (place rs zs s) (fill rs ws zs s).
Proof.
  revert ws zs s. induction rs as [|r rs IH]; intros [|w ws] [|z zs] s Len; try discriminate; try solve [repeat split; auto].
  injection Len as Len. cbn [place fill].
  destruct (IH ws zs (set_reg S64 (snd r) z (bare (via w z s))) Len) as (B & M & R).
  assert (Same : scratch s (bare (via w z s))).
  { destruct w as [k src]. destruct src; try solve [repeat split; auto].
    all: cbn [via read_aux]; try (unfold read_aux; destruct (get_reg S64 R13 s =? 0)).
    all: split; [reflexivity|]; split; [reflexivity|]; intros q Ne; destruct q; try reflexivity; contradiction. }
  destruct (place_scratch (r::rs) (z::zs) _ _ Same) as (B' & M' & R').
  split; [exact (eq_trans B B')|]. split; [exact (eq_trans M M')|]. intros q Ne. rewrite R by exact Ne. now apply R'.
Qed.

Definition prepared u body := set_reg S64 RSI body (set_reg S64 RDI (get_reg S64 RBX u) u).

Lemma packet_entry w R f ys zs u s body addr :
  delivered R (fn_params f) ys zs -> Forall (fun z => wrap S64 z = z) zs ->
  (forall n k, In (k,n) (fn_params f) -> In (P,n) (fn_params f) -> k = P) ->
  scratch (place bank (firstn 4 zs) s) u -> 8 <= stack s -> stack_values s (stack s) (skipn 4 zs) ->
  initial w = push_address (prepared u body) addr ->
  paired_at w R (fn_params f) [] (args_of f) (bindings f ys).
Proof.
  intros Given Wide Unique (B & M & Reg) Space Extra Entry.
  replace (bytes (place bank (firstn 4 zs) s)) with (bytes s) in B by
    (destruct zs as [|a [|b [|c [|d tail]]]]; reflexivity).
  assert (SP : stack (prepared u body) = stack s).
  { change (get_reg S64 RSP u = get_reg S64 RSP s). rewrite Reg by discriminate. apply place_other. cbn; intuition discriminate. }
  eapply received; [exact Given|exact Wide|exact Unique| |].
  - intros r Lane. rewrite Entry. destruct Lane as [<-|[<-|[<-|[<-|[]]]]]; apply Reg; discriminate.
  - rewrite Entry,pushed_stack by lia. rewrite SP,Z.sub_add. unfold push_address. rewrite SP,wrap_small by (pose proof (get_reg_range S64 RSP s); unfold stack in *; lia).
    cut (forall v, bytes v = write_at S64 (bytes u) (stack s-8) addr ->
      forall p, stack s <= p -> stack_values s p (skipn 4 zs) -> stack_values v p (skipn 4 zs));
      [intros H; apply H; [reflexivity|lia|exact Extra]|].
    clear -B. intros v Bytes. induction (skipn 4 zs) as [|z tail IH]; intros p Low Extra; [constructor|]. split.
    + rewrite <- (proj1 Extra). apply read_at_agree. intros i I. rewrite Bytes. unfold write_at. rewrite write_bytes_outside by (cbn in I |- *; lia). now rewrite B.
    + apply IH; [lia|exact (proj2 Extra)].
Qed.
