(** The caller's local stays live while the callee allocates a second
    object above it. The callee calls a third file and then retires
    only its own object. *)
From Stdlib Require Import List String ZArith Lia Bool Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Validate ExternalMachine ExternalCalls Identity.
From Backend Require Import LData LMachine LIR LPath LBank LReady LPremises OpenIR SelectLocalSpace InitialCaps LocatedMemory SelectTerms SelectCrossEdge.
From Backend Require LinkedIR LinkedRows SelectRecursive LocalNested LocalLinked ImageExtended.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
(** The second slot begins one aligned stride above the first. *)
Definition lo2 := lo + 16.
(** The callee receives an identity distinct from the caller's live object. *)
Definition cell2 := new_id mw lo2.
(** The callee's cleanup list omits the suspended caller's object. *)
Definition own2 := [(TAtom "cell",Some cell2)].
(** The two writes affect the global while both locals remain live. *)
Definition w1 := SelectRecursive.written mw lo2 p.
(** The override first writes 29 to the second global. *)
Definition w29 := store_bytes w1 8192 8 29.
(** The helper overwrites that value while the caller remains suspended. *)
Definition w73 := store_bytes w29 8192 8 73.
(** The callee returns the memory left after retiring its own slot. *)
Definition out2 := match invalidate_locals own2 w73 with Some t => t | _ => w73 end.
(** The first store already left canonical bytes for the next allocation. *)
Lemma mw_bytes : canonical_memory mw.
Proof. exact (proj1 (proj2 inputs)). Qed.
(** The second slot misses both global objects and the live caller slot. *)
Lemma fresh2 : fresh mw (local_req 8) lo2.
Proof.
  split; [vm_compute; easy|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|].
  intros b reg E _ Coll.
  change (object_region b [mkRegion cell (lo+8) Stack Live;mkRegion (Oid 4096 O) 4104 GlobalData Live;mkRegion (Oid 8192 O) 8200 GlobalData Live] = Some reg) in E.
  rows E; vm_compute in Coll; discriminate.
Qed.
(** The helper may write only through the second global pointer. *)
Lemma library2 : E_safe gc ds [WPtr q] w29 RetVoid w73.
Proof.
  exists [],w29,[],[mkSpan q 8],[],[]. split; [constructor|].
  split; [intros s [<-|[]]; apply (argument_cap _ _ _ q); now left|]. split; [intros z []|].
  split.
  - split; [intros z r E; exists r; exact E|]. split; [intros z r E; exists r; auto|].
    split; [|intros; now left]. intros x No. cbn [w73 store_bytes m_bytes m_aux].
    destruct (_ && _) eqn:T; [|now split]. exfalso. apply No. left. exists (mkSpan q 8).
    split; [now left|]. split; [split; [vm_compute; easy|eexists; eexists; repeat split; reflexivity]|].
    rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in T. exact T.
  - split.
    + apply store_bound, store_bound, store_bound.
      change (canonical_memory (allocated mw (local_req 8) lo2)).
      apply allocated_memory. exact mw_bytes.
    + split; [vm_compute; repeat split; auto; discriminate|constructor].
Qed.
(** The link table leaves the helper call to the library. *)
Lemma leaf2 : LinkedIR.E_link links gc ds [WPtr q] w29 RetVoid w73.
Proof. exists O. split; [reflexivity|exact library2]. Qed.
(** The third file writes its own value before invoking the helper. *)
Lemma crossing2 : LinkedIR.E_link links gb ps [WPtr q] w1 RetVoid w73.
Proof.
  eapply LinkedIR.compiled_return with (dst:=gc) (f:=paint); [reflexivity|reflexivity|reflexivity|].
  exists [WPtr q],None. eexists. exists (-1). eexists. exists RetVoid.
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split.
  - core w1. core w1. core w29. call_at ds leaf2. apply rt_refl.
  - repeat split; reflexivity.
Qed.
(** The worker takes the next aligned slot because the caller still owns the first one. *)
Lemma wrapper2 : LinkedIR.E_link links ga ws [WPtr p;WPtr q] mw (Ret (WInt 61)) out2.
Proof.
  eapply LinkedIR.compiled_return with (dst:=gb) (f:=wrapfn); [reflexivity|reflexivity|reflexivity|].
  exists [WPtr p;WPtr q],None. eexists. exists (-1). eexists. exists (Ret (WInt 61)).
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split.
  - core mw. core mw. core mw. eapply rt_trans; [apply rt_step,open_core; eapply step_fresh with (base:=lo2); [reflexivity|exact fresh2]|].
    advance (allocated mw (local_req 8) lo2). core (allocated mw (local_req 8) lo2). core w1. call_at ps crossing2.
    advance w73. core w73. core w73. core w73. core w73. core out2. apply rt_refl.
  - repeat split; reflexivity.
Qed.
(** The caller can pass both globals without passing its own local. *)
Lemma input2 : LocalNested.input files ga ws [WPtr p;WPtr q] mw.
Proof.
  destruct (proj2 inputs) as (Bytes & Empty & G & (Glob & Aux & Arg) & _).
  split; [exact Bytes|]. split; [exact Empty|]. split; [exact G|]. split.
  - split; [exact Glob|]. split; [exact Aux|]. intros z [E|[E|[]]]; injection E as <-.
    + destruct (Glob p (or_introl eq_refl)) as (r & At & K). exists r. split; [exact At|]. rewrite <- K. discriminate.
    + apply Arg. now left.
  - split; [repeat constructor; vm_compute; easy|reflexivity].
Qed.
(** Cleanup leaves the caller's bytes and shadow intact and retires the callee's object. *)
Theorem stacked : (object_region cell (m_regions out2) = Some (mkRegion cell (lo+8) Stack Live) /\
  (forall x, lo <= x < lo+8 -> m_bytes out2 x = m_bytes mw x /\ m_aux out2 x = m_aux mw x) /\
  object_region cell2 (m_regions mw) = None /\ object_region cell2 (m_regions out2) = Some (LinkedRows.dead cell2) /\
  ImageExtended.identities files out2)%type.
Proof.
  destruct (LocalLinked.protected_rows files links _ _ _ _ _ _ targets input2 wrapper2) as [Rows _].
  destruct (Rows cell 8 (fun H => H) eq_refl (fun i I => exclusive (lo+i) ltac:(lia))) as [Row Cells].
  split; [exact Row|]. split.
  - intros x X. pose proof (proj2 (Cells (x-lo) ltac:(lia))) as H.
    change (Values.addr cell) with lo in H. replace (lo + (x-lo)) with x in H by lia. exact H.
  - split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    exact (proj1 (proj2 (LocalLinked.keeps_sources files links _ _ _ _ _ _ targets input2 wrapper2))).
Qed.
