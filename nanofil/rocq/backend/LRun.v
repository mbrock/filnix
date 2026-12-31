(** The collector must still find the saved pointer while the helper
    runs. We replay the emitted instructions and inspect the registered
    frame before checking the return to the original caller. *)
From Stdlib Require Import List String ZArith Lia Bool Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEdge FunctionImage LData LMachine LIR.
From Backend Require MachineReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
(** The root receives both global pointers in the initial machine. *)
Definition first := mkFunctionCall "pizlonatedFIP12770_root" root [WPtr p;WPtr q] m0 input.
Local Abbreviation reached := (reaches files locate reloc i first).
(** Each successful replay supplies a reachable state for the observation at its last step. *)
Lemma replayed n (P : list (@event 3) -> Fin.t 3 -> nat -> machine -> Prop) :
  (match run n with Some (l,z,r,t) => P l z r t | None => False end) ->
  exists l z r t, reached l z r t /\ P l z r t.
Proof.
  assert (Begin : reached [] i 5 input) by (apply begin_at; reflexivity).
  destruct (run n) as [[[[l z] r] t]|] eqn:E; [|contradiction].
  intro H. exists l,z,r,t. exact (conj (MachineReplay.sound files locate reloc i first n _ _ _ _ Begin _ _ _ _ E) H).
Qed.
(** The two call events identify the worker whose saved pointer we inspect during the override. *)
Definition seen line value (l:list (@event 3)) (z:Fin.t 3) (r:nat) t := match l with
  | [into caller site u dst entry;into src _ _ mid _] =>
    src = i /\ mid = j /\ caller = j /\ site = 187%nat /\ dst = k /\ entry = 5%nat /\ z = k /\ r = line /\
    top u = 131152 /\ word_at u 131232 = 4096 /\ word_at u 131216 = 4096 /\ word_at u 8192 = 17 /\
    top t = 131096 /\ word_at t 131096 = 131152 /\ word_at t 131232 = 4096 /\ word_at t 131216 = 4096 /\ word_at t 8192 = value /\
    aux_index t (word_at t (word_at t 131160)) 2 /\ word_at t 131184 = 131208 /\ word_at t 131208 = 2 /\
    aux_readable t 131184 /\ aux_readable t 131208 /\ aux_readable t 131216 /\ aux_readable t 131224
  | _ => False end.
(** The collector can follow the frame chain to both words of the saved pointer. *)
Definition registered line value := exists l t, reached l k line t /\ linked_frame t (saved_origin t) 131152 (word_at t 131160) /\
  aux_storage t 131152 131152 (word_at t 131160) 131216 /\ word_at t 131216 = 4096 /\ word_at t 131232 = 4096 /\ word_at t 8192 = value.
(** The observed links and readable slots justify the collector's lookup. *)
Lemma registration line value : (exists l z r t, reached l z r t /\ seen line value l z r t) -> registered line value.
Proof.
  intros (l & z & r & t & Reach & Seen).
  destruct l as [|[s a0 u d e|] [|[f g v h w|] [|x xs]]]; try contradiction.
  destruct Seen as (_ & _ & _ & _ & _ & _ & -> & -> & _ & _ & _ & _ & T & P & Val & Cap & New & I & Slot & Count & R & R0 & R1 & R2).
  eexists. exists t. split; [exact Reach|]. split.
  - unfold linked_frame. rewrite T. pose proof (SelectRuntime.parent _ _ (saved_origin t) _ _ (SelectRuntime.current t 131096 _ ltac:(lia)) ltac:(lia)) as F.
    rewrite P in F. exact F.
  - split; [|auto]. exists 2. split; [exact I|]. change (valid_aux t 131152 131152 (word_at t (word_at t 131160)) 131184 /\ aux_locations t 131184 131216).
    split.
    + split; [assumption|]. rewrite Slot. right. split; [left; lia|]. split; [assumption|]. rewrite Count.
      split; [vm_compute; easy|]. intros n N. assert (n=0 \/ n=1) by lia. destruct H as [-> | ->]; assumption.
    + right. rewrite Slot. split; [lia|]. right. exists 0. rewrite Count. lia.
Qed.
(** The pointer stays registered across the helper's write of 73 over 29. *)
Example helper_call : registered 189 29 /\ registered 190 73.
Proof.
  split; apply registration; [apply (replayed 165 (seen 189 29))|apply (replayed 166 (seen 190 73))]; vm_compute; repeat split; easy.
Qed.
(** After both returns the root must restore the original stack and retain the helper's write. *)
Definition exit_state (l:list (@event 3)) (z:Fin.t 3) (r:nat) t := match l with
  | [back f g a0 v;back h d b0 u;into _ _ _ _ _;into _ _ _ _ _] =>
    f=j /\ g=i /\ a0=29%nat /\ h=k /\ d=j /\ b0=188%nat /\ z=i /\ r=38%nat /\
    word_at u 131216=4096 /\ word_at u 131232=4096 /\ reg64_at v RDX=61 /\ stack t=131400 /\ word_at t (tls input + thread_top_frame)=0 /\
    match nth_error a r with Some line => match FunctionImage.step files locate reloc z r (fun _ => false) line t with
      | Some (done (Procedure (Returned x)),s) => x=42 /\ reg64_at s RDX=61 /\ word_at s 8192=73 /\ stack s=131408
      | _ => False end | _ => False end
  | _ => False end.
(** The emitted code reaches the root's final return with the expected result of 61. *)
Example returned : exists l z r t, reached l z r t /\ exit_state l z r t.
Proof. apply (replayed 240 exit_state). vm_compute. now repeat split. Qed.
