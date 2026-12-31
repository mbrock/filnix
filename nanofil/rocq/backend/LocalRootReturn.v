(** Returning from a function ends the lifetime of its local objects.
    We compare the machine return with the IR step that invalidates the
    local object and check that the caller keeps its memory. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics Runtime ExternalMachine Identity.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage MachineReplay LMachine LIR BLive SelectContext SelectFramedSafety SelectFootprint.
From Backend Require BTied Ledger History LockHelpers SelectBank OpenIR.
From Backend Require Import LocalRootReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma bank : Ledger.account world0 m0 post.
Proof.
  assert (Carry : History.carry world0 m0 pre own).
  { split; [apply allocated_persists|]. intros c ls Rows S High Stable x n Start N R.
    apply SelectBank.install. exact (S High Stable x n Start N R). }
  exists []. split; [exact (History.finish world0 m0 pre post own Carry eq_refl)|]. split; intros b Bad; contradiction.
Qed.
Lemma fit : objects_fit (m_regions post).
Proof.
  intros b r F. change (object_region b (mkRegion cell lo Stack Freed :: m_regions m0) = Some r) in F.
  change ((if oid_eqb cell b then Some (mkRegion cell lo Stack Freed) else object_region b (m_regions m0)) = Some r) in F.
  destruct (oid_eqb cell b) eqn:E; [apply oid_eqb_eq in E; subst b; injection F as <-;vm_compute;easy|].
  rows F; vm_compute;easy.
Qed.
Lemma no_chain v a p o : ~ frame_chain v 0 a p o.
Proof. intro Path. induction Path; contradiction. Qed.
Lemma retained_after : retained world0 start post after (plain (fun _ => False)) (fun _ => false) (fun _ => 0).
Proof.
  constructor.
  - vm_compute. reflexivity.
  - apply LockHelpers.clean.
  - intros g Bad. contradiction.
  - intros v Map Move. constructor; intros; contradiction.
  - intros n g flag Bad. discriminate.
  - intros x X b r Bad. contradiction.
  - split; [intros lw b flag (i & r & a & Bad & _)|intros lw n (i & r & a & Bad & _)]; contradiction.
  - exact meta.
Qed.
Theorem live E : BTied.returned E world0 BLive.ge call 42 after RetVoid pre.
Proof.
  exists post. split; [|exact bank]. split.
  2: { split; [exact fit|]. intros [|n k|rs] Eq; [|discriminate Eq|discriminate Eq]. exists []. reflexivity. }
  destruct (BLive.run E) as (fr & ir & Frame & Run & Parents & Final & Mem & Locals & Pop).
  exists fr,(-1),ir,(plain (fun _ => False)),(fun _ => false),(fun _ => 0).
  split; [exact Frame|]. split; [lia|]. split; [exact Run|]. split; [exact Parents|]. split; [exact Final|].
  split; [exact I|]. split; [exact Mem|]. split; [exact Pop|]. split; [intros n i _ Bad;contradiction|].
  split; [vm_compute;reflexivity|]. split.
  { split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
    split; [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; vm_compute;reflexivity|vm_compute;reflexivity]. }
  assert (Head : top_link start start = 0) by (vm_compute;reflexivity).
  assert (Next : top_link start after = 0) by (vm_compute;reflexivity).
  split.
  { intros p o Path. change (frame_chain after (top_link start start) (word_at after (top_link start start+8)) p o) in Path.
    rewrite Head in Path. contradiction (no_chain _ _ _ _ Path). }
  split.
  { intros [|n k|rs] Eq; [|discriminate Eq|discriminate Eq]. split; [vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
    exists 0,0,CNone. split; [vm_compute;now split|]. split; [left;left;split;[constructor|now left]|]. repeat split. }
  split; [exact retained_after|]. split; [reflexivity|]. split; [intros;vm_compute;reflexivity|]. split; [vm_compute;reflexivity|].
  split.
  { change (context_slots world0 start (plain (fun _ => False)) post after (stack after)). unfold context_slots. rewrite Next.
    split; [split; [exists []; reflexivity|]|split; [|split]]; intros p o Path; contradiction (no_chain _ _ _ _ Path). }
  constructor; try solve [intros x Bad;contradiction|intros p cap Bad;contradiction].
  intros p o Path. change (frame_chain start (top_link start start) (saved_origin start) p o) in Path.
  rewrite Head in Path. contradiction (no_chain _ _ _ _ Path).
Qed.

(** The replay shows the local object on the stack before the return.
    The IR marks that same object as freed when the caller regains control. *)
Theorem observed E :
  (match trace 20 with Some ([],_,20%nat,u) => stack u = 131296 /\ word_at u 131312 = 131320 /\ word_at u 131320 = 2 | _ => False end) /\
  reaches fs loc rel z call [] z 50 before /\ nth_error text 50 = Some (ins0 "ret" []) /\
  FunctionImage.step fs loc rel z 50 (fun _ => false) (ins0 "ret" []) before = Some (done (Procedure (Returned 42)),after) /\
  BTied.returned E world0 BLive.ge call 42 after RetVoid pre /\
  object_region cell (m_regions pre) = Some (mkRegion cell (lo+8) Stack Live) /\
  invalidate_locals own pre = Some post /\ object_region cell (m_regions post) = Some (mkRegion cell lo Stack Freed) /\ pre <> post.
Proof.
  split; [vm_compute; repeat split|]. destruct machine_return as (Path & Line & Step).
  destruct BLive.changed as (Before & After & Ne & _). do 3 (split; [assumption|]).
  split; [apply live|]. split; [exact Before|]. split; [reflexivity|auto].
Qed.
