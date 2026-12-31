(** A second call reuses the same address under a new object identity.
    The caller's local stays live across both calls, and the first
    identity remains dead. *)
From Stdlib Require Import List String ZArith Lia Bool Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Validate ExternalMachine ExternalCalls Identity.
From Backend Require Import LData LMachine LIR LPath LBank LReady LPremises LStacked OpenIR SelectLocalSpace InitialCaps LocatedMemory SelectTerms SelectCrossEdge.
From Backend Require LinkedIR LinkedRows SelectRecursive LocalNested LocalLinked.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
(** The allocator chooses an identity in the memory after the first return. *)
Definition cell3 := new_id out2 lo2.
(** Cleanup must now retire the replacement identity. *)
Definition own3 := [(TAtom "cell",Some cell3)].
(** We replay the two writes with the second identity in the region table. *)
Definition x1 := SelectRecursive.written out2 lo2 p.
(** The override resets the global to 29 on the second call. *)
Definition x29 := store_bytes x1 8192 8 29.
(** The helper restores 73 without touching either stack slot. *)
Definition x73 := store_bytes x29 8192 8 73.
(** The second return leaves both successive identities in the region history. *)
Definition out3 := match invalidate_locals own3 x73 with Some t => t | _ => x73 end.
(** The second call starts from the actual result of the first call. *)
Definition first_answer := LocalLinked.linked files links targets _ _ _ _ _ _ wrapper2 input2.
(** The first return supplies canonical bytes for reuse. *)
Lemma out2_bytes : canonical_memory out2.
Proof. exact (proj1 first_answer). Qed.
(** The dead region no longer blocks allocation at its base. *)
Lemma fresh3 : fresh out2 (local_req 8) lo2.
Proof.
  split; [vm_compute; easy|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|].
  intros b reg E Lv Coll.
  change (object_region b [mkRegion cell2 lo2 Stack Freed;mkRegion cell (lo+8) Stack Live;mkRegion (Oid 4096 O) 4104 GlobalData Live;mkRegion (Oid 8192 O) 8200 GlobalData Live] = Some reg) in E.
  rows E; first [discriminate Lv|vm_compute in Coll; discriminate].
Qed.
(** The library write still targets only the second global. *)
Lemma library3 : E_safe gc ds [WPtr q] x29 RetVoid x73.
Proof.
  exists [],x29,[],[mkSpan q 8],[],[]. split; [constructor|].
  split; [intros s [<-|[]]; apply (argument_cap _ _ _ q); now left|]. split; [intros z []|].
  split.
  - split; [intros z r E; exists r; exact E|]. split; [intros z r E; exists r; auto|].
    split; [|intros; now left]. intros x No. cbn [x73 store_bytes m_bytes m_aux].
    destruct (_ && _) eqn:T; [|now split]. exfalso. apply No. left. exists (mkSpan q 8).
    split; [now left|]. split; [split; [vm_compute; easy|eexists; eexists; repeat split; reflexivity]|].
    rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in T. exact T.
  - split.
    + apply store_bound, store_bound, store_bound.
      change (canonical_memory (allocated out2 (local_req 8) lo2)).
      apply allocated_memory. exact out2_bytes.
    + split; [vm_compute; repeat split; auto; discriminate|constructor].
Qed.
(** The library implements the innermost call again. *)
Lemma leaf3 : LinkedIR.E_link links gc ds [WPtr q] x29 RetVoid x73.
Proof. exists O. split; [reflexivity|exact library3]. Qed.
(** The compiled override runs with the new object live. *)
Lemma crossing3 : LinkedIR.E_link links gb ps [WPtr q] x1 RetVoid x73.
Proof.
  eapply LinkedIR.compiled_return with (dst:=gc) (f:=paint); [reflexivity|reflexivity|reflexivity|].
  exists [WPtr q],None. eexists. exists (-1). eexists. exists RetVoid.
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split.
  - core x1. core x1. core x29. call_at ds leaf3. apply rt_refl.
  - repeat split; reflexivity.
Qed.
(** The worker returns the saved value before its new identity retires. *)
Lemma wrapper3 : LinkedIR.E_link links ga ws [WPtr p;WPtr q] out2 (Ret (WInt 61)) out3.
Proof.
  eapply LinkedIR.compiled_return with (dst:=gb) (f:=wrapfn); [reflexivity|reflexivity|reflexivity|].
  exists [WPtr p;WPtr q],None. eexists. exists (-1). eexists. exists (Ret (WInt 61)).
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split.
  - core out2. core out2. core out2. eapply rt_trans; [apply rt_step,open_core; eapply step_fresh with (base:=lo2); [reflexivity|exact fresh3]|].
    advance (allocated out2 (local_req 8) lo2). core (allocated out2 (local_req 8) lo2). core x1. call_at ps crossing3.
    advance x73. core x73. core x73. core x73. core x73. core out3. apply rt_refl.
  - repeat split; reflexivity.
Qed.
(** The first return supplies the input facts for the second call. *)
Lemma input3 : LocalNested.input files ga ws [WPtr p;WPtr q] out2.
Proof.
  destruct first_answer as (Bytes & Book & G & (Glob & Aux & _) & _).
  split; [exact Bytes|]. split; [exact (LinkedRows.empty_rows _ _ _ Book)|]. split; [exact G|]. split.
  - split; [exact Glob|]. split; [exact Aux|]. intros z [E|[E|[]]]; injection E as <-.
    + destruct (Glob p (or_introl eq_refl)) as (r & At & K). exists r. split; [exact At|]. rewrite <- K. discriminate.
    + destruct (Glob q (or_intror (or_introl eq_refl))) as (r & At & K). exists r. split; [exact At|]. rewrite <- K. discriminate.
  - split; [repeat constructor; vm_compute; easy|reflexivity].
Qed.
(** Both retired identities share an address, but neither can name the surviving object. *)
Theorem reuse : (Values.addr cell3 = Values.addr cell2 /\ cell3 <> cell2 /\
  object_region cell (m_regions out3) = Some (mkRegion cell (lo+8) Stack Live) /\
  (forall x, lo <= x < lo+8 -> m_bytes out3 x = m_bytes mw x /\ m_aux out3 x = m_aux mw x) /\
  object_region cell2 (m_regions out3) = Some (LinkedRows.dead cell2) /\
  object_region cell3 (m_regions out3) = Some (LinkedRows.dead cell3))%type.
Proof.
  split; [reflexivity|]. split; [vm_compute; discriminate|].
  destruct (LocalLinked.protected_rows files links _ _ _ _ _ _ targets input2 wrapper2) as [Rows _].
  destruct (Rows cell 8 (fun H => H) eq_refl (fun i I => exclusive (lo+i) ltac:(lia))) as [Row Cells].
  destruct (LocalLinked.protected_rows files links _ _ _ _ _ _ targets input3 wrapper3) as [Rows' _].
  destruct (Rows' cell 8 (fun H => H) Row (fun i I => proj1 (Cells i I))) as [Row' Cells'].
  split; [exact Row'|]. split.
  - intros x X. pose proof (proj2 (Cells (x-lo) ltac:(lia))) as H. pose proof (proj2 (Cells' (x-lo) ltac:(lia))) as H'.
    change (Values.addr cell) with lo in H,H'. replace (lo + (x-lo)) with x in H,H' by lia.
    split; [rewrite (proj1 H'); exact (proj1 H)|rewrite (proj2 H'); exact (proj2 H)].
  - split; vm_compute; reflexivity.
Qed.
