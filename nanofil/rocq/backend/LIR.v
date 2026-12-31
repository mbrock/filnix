(** The worker stores a pointer in its local object. The other file
    and the helper write different values to a separate object, so
    the final memory distinguishes the two writes. *)
From Stdlib Require Import List String ZArith Lia Bool Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Validate ExternalMachine ExternalCalls Identity.
From Backend Require Import LData LMachine OpenIR SelectLocalSpace InitialCaps.
From Backend Require LinkedIR SelectRecursive SelectLocalFrame SelectBank History LocalEffect LocatedMemory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
(** The reserve begins above all live data and includes one aligned slot. *)
Definition lo := 140737488355328.
(** The worker needs one stride in addition to the stack allowance. *)
Definition budget := 16 + (131400 - (65536 - 32768)).
(** The reserve ends just beyond the last byte of that allowance. *)
Definition hi := lo + budget.
(** The globals start with different values so that a swapped pointer changes the result. *)
Definition m0 := mkMem (fun x => if x =? 4096 then 61 else if x =? 8192 then 17 else 0)
  [mkRegion (Oid 4096 O) 4104 GlobalData Live;mkRegion (Oid 8192 O) 8200 GlobalData Live] (fun _ => CNone) (fun _ => None).
(** The worker owns the first fresh identity until it returns. *)
Definition cell := new_id m0 lo.
(** Cleanup uses the worker's binding to retire exactly this identity. *)
Definition own := [(TAtom "cell",Some cell)].
(** The worker saves the pointer before either write to the second global. *)
Definition mw := SelectRecursive.written m0 lo p.
(** The override writes 29 through the second pointer. *)
Definition m29 := store_bytes mw 8192 8 29.
(** The helper replaces the override's value before returning. *)
Definition m73 := store_bytes m29 8192 8 73.
(** The worker releases its slot after both calls have returned. *)
Definition out := match invalidate_locals own m73 with Some t => t | _ => m73 end.
(** The three sites record the continuations that resume after each call. *)
Definition ds := mkCallSite (TAtom "entry") CVoid (TAtom "dye") [Arg P (Tmp (TAtom "q"))] [] JRetVoid.
(** The worker resumes at the load from its saved local. *)
Definition ps := mkCallSite (TAtom "entry") CVoid (TAtom "paint") [Arg P (Tmp (TAtom "q"))]
  (flat_map (fun blk => skipn 4 (b_insts blk)) (fn_blocks (worker (TAtom "q")))) (JRet (Tmp (TAtom "result"))).
(** The root forwards the wrapper's integer result. *)
Definition ws := mkCallSite (TAtom "entry") (CResult (TAtom "r") L) (TAtom "wrap")
  [Arg P (Tmp (TAtom "p"));Arg P (Tmp (TAtom "q"))] [] (JRet (Tmp (TAtom "r"))).
(** Only the wrapper and the override have compiled destinations in another file. *)
Definition links : LinkedIR.links := fun _ n =>
  if name_eqb n (fn_name paint) then Some (gc,paint) else
  if name_eqb n (fn_name wrapfn) then Some (gb,wrapfn) else None.
Ltac rows H := cbn [m0 m_regions object_region r_id] in H;
  repeat match type of H with context [if oid_eqb ?u ?v then _ else _] => destruct (oid_eqb u v) eqn:? in H end; try discriminate;
  injection H as <-; match goal with E : oid_eqb _ _ = true |- _ => apply oid_eqb_eq in E; subst end.
(** Both initial objects lie below the entire reserve. *)
Lemma space : room (lo,hi) m0 budget.
Proof.
  unfold hi,budget,lo. do 4 (split; [vm_compute; easy|]).
  intros x X d r E. rows E; cbn; lia.
Qed.
(** The allocator can grant the worker its first slot. *)
Lemma fresh0 : fresh m0 (local_req 8) lo.
Proof. eapply clean_fresh; [exact space|unfold budget; lia|unfold budget; lia]. Qed.
(** Changing payload bytes alone preserves the pointer sources. *)
Lemma sources m : m_regions m = m_regions mw -> m_aux m = m_aux mw -> sources_ok gc [WPtr q] m.
Proof.
  intros R U. split; [intros z [<-|[<-|[]]]; eexists; rewrite R; now split|]. split.
  - intro x. rewrite U. cbn [mw SelectRecursive.written store_bytes store_aux allocated m_aux m0].
    destruct (x =? lo); [eexists; rewrite R; split; [reflexivity|discriminate]|].
    destruct (_ && _); exact I.
  - intros z [E|[]]. injection E as <-. eexists. rewrite R. split; [reflexivity|discriminate].
Qed.
(** The helper writes eight bytes through its argument and returns no value. *)
Lemma library : E_safe gc ds [WPtr q] m29 RetVoid m73.
Proof.
  exists [],m29,[],[mkSpan q 8],[],[]. split; [constructor|].
  split; [intros s [<-|[]]; apply (argument_cap _ _ _ q); now left|]. split; [intros z []|].
  split.
  - split; [intros z r E; exists r; exact E|]. split; [intros z r E; exists r; auto|].
    split; [|intros; now left]. intros x No. cbn [m73 store_bytes m_bytes m_aux].
    destruct (_ && _) eqn:T; [|now split]. exfalso. apply No. left. exists (mkSpan q 8).
    split; [now left|]. split; [split; [vm_compute; easy|eexists; eexists; repeat split; reflexivity]|].
    rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in T. exact T.
  - split.
    + apply LocatedMemory.store_bound, LocatedMemory.store_bound, LocatedMemory.store_bound.
      change (LocatedMemory.canonical_memory (allocated m0 (local_req 8) lo)).
      apply LocatedMemory.allocated_memory. intro x. cbn [m0 m_bytes]. destruct (x =? 4096),(x =? 8192); lia.
    + split; [vm_compute; repeat split; auto; discriminate|constructor].
Qed.
