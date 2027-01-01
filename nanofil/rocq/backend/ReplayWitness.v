(** A library stores the caller's integer in a private cell and returns a status.
    The caller receives only the function pointer and the integer. The ordinary
    IR machine checks the function pointer before the service runs. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics Validate Single
  ExternalCalls ExternalMachine IRNotation.
From Backend Require Import Regs Located LocatedAllocation LocatedLive LocatedNeed
  LocatedSharedCaps OpenIR OpenLocated.
From Backend Require LinkedIR LocatedMemory.
From Backend Require Import OpaqueService.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition send := ir_fn{ "export" "send"(P %"p", W %"x") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"p";
    rawcall %"r" : W = %"q"(W %"x") => ret %"r"
} }.
Definition md := [IFunc send].
Definition ge := mkEnvironment md [] free_res None [4096].
Definition lo := OpenLocated.layout_of md.
Definition root := mkPtr 64 (Obj (Oid 64 O)).
Definition heap := mkMem (fun _ => 0) [mkRegion (Oid 64 O) 68 Heap Live]
  (fun _ => CNone) (fun _ => None).
Definition written := store_bytes heap 64 4 13.
Definition fn := WPtr (pointer 4096).
Definition reply := ReturnAt 4096 (TAtom "q") (TAtom "entry") (CResult (TAtom "r") W)
  [Arg W (Tmp (TAtom "x"))] [] ir{ ret %"r" } [WInt 13] (Ret (WInt 42)) written.
Definition save : service := fun _ b d a xs m o t =>
  b = 4096 /\ (exists n, d = CResult n W) /\ (exists v, a = [Arg W v]) /\
  exists i, xs = [WInt i] /\ store_res Ww m 64 (ptr_cap root) (WInt i) = Some (ok,t) /\ o = Ret (WInt 42).

Lemma bounded : bound [root] ge (dest reply) (actual reply) heap (answer reply) written.
Proof.
  intros s Result. exists [],heap,[],[mkSpan root 4],[],[WInt 42]. split; [constructor|].
  split; [intros a [<-|[]]; apply global_cap; now left|]. split; [intros b []|]. split.
  - apply local_store_bytes. intros a Inside. left. exists (mkSpan root 4).
    split; [now left|]. split; [|exact Inside]. split; [cbn; lia|].
    exists (Oid 64 O),(mkRegion (Oid 64 O) 68 Heap Live). repeat split.
  - split; [apply LocatedMemory.store_bound; intro; cbn; lia|].
    split; [rewrite Result; repeat split; cbn; lia|constructor; [exact I|constructor]].
Qed.

Definition cfg := mkConfig (mkFrame send [(TAtom "q",fn);(TAtom "x",WInt 13);(TAtom "p",fn)]
  [] None (source reply)) [] heap (-2).
Definition homes : Located.store := fun h => match h with
  | HReg HR12 => CWord (WInt 4096) | HSlot 40 => CCap (OpaqueFn 4096)
  | HReg HRbx => CNarrow 13 | HGhost _ false => CWord fn | _ => CWord (WInt 0) end.
Definition updated : Located.store := fun h => match h with HReg HR10 => CNarrow 42 | _ => homes h end.
Definition here := mkLConfig (placed (c_frame cfg) homes) [] heap (-2).
Definition next := mkLConfig (mkLFrame send updated [] None (target reply)) [] written (-2).

Lemma located E : lstep_with [root] E save ge lo (Some reply) here next.
Proof.
  exists homes,homes,updated,(put (TAtom "r") (WInt 42) (view (lo_place lo send) homes)).
  split; [intros h H; reflexivity|]. split.
  - split; [vm_compute; repeat split|]. split; [vm_compute; reflexivity|]. split.
    + split; [reflexivity|]. split; [eexists; reflexivity|]. split; [eexists; reflexivity|].
      exists 13. repeat split.
    + split; [exact bounded|vm_compute; reflexivity].
  - split; [intros h H; reflexivity|]. split; [|reflexivity]. split.
    + intros n k Listed. vm_compute in Listed. destruct Listed as [Eq|[Eq|[Eq|[Eq|[]]]]];
        injection Eq as <- <-; intros; vm_compute; reflexivity.
    + intros [r| | ] Keep; try reflexivity. destruct r; try reflexivity.
      exfalso. apply (Keep (TAtom "r") W); vm_compute; tauto.
Qed.

Lemma accepted : valid md = Some true /\ plain_module md /\ no_dropped_reads md.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros f [Eq|[]]. injection Eq as <-. vm_compute. reflexivity.
  - intros f pl rc bs b i [Eq|[]]. injection Eq as <-. intros _ _ _ [<-|[]] [<-|[<-|[]]]; exact I.
Qed.

Lemma prefix : tracked md cfg /\ invariant needed lo md cfg here.
Proof.
  destruct accepted as [V [Plain _]]. split.
  - eapply (open_history no_import md ge send [fn;WInt 13]
      (mkFrame send [(TAtom "x",WInt 13);(TAtom "p",fn)] [] None (Enter (TAtom "entry") None))
      heap (-1) cfg V Plain eq_refl (or_introl eq_refl) eq_refl).
    unfold open_reachable. eapply rt_trans.
    + apply rt_step,open_core,step_next. vm_compute. reflexivity.
    + apply rt_step,open_core,step_next. vm_compute. reflexivity.
  - eapply linked with (D := fun n => In n (map fst (function_temps send))); [now left|constructor| |intros n H; exact H|].
    + eapply exec_ready with (b := hd (mkBlock (TAtom "entry") [] [] JRetVoid) (fn_blocks send)) (k := 1%nat);
        try reflexivity; [cbn; lia|].
      split; [discriminate|]. intros n s d [Eq|[Eq|[Eq|[Eq|[]]]]];
        injection Eq as <- <- <-; cbn; intuition.
    + intros n [N _]. destruct N as [<-|[<-|[<-|[<-|[]]]]]; vm_compute; reflexivity.
Qed.

Example returned L : let E := LinkedIR.E_link_roots [root] L in
  lstep_with [root] E save ge lo (Some reply) here next /\
  (forall s, ~ open_site ge cfg s) /\
  exists d, OpaqueService.step [root] E save ge (Some reply) cfg d /\
    invariant needed lo md d next /\ final ge d (Ret (WInt 42)) /\
    load_bytes (c_mem cfg) 64 4 = 0 /\ load_bytes (c_mem d) 64 4 = 13.
Proof.
  intro E. split; [apply located|]. split; [apply (not_named ge cfg reply); repeat split|].
  destruct accepted as (V & Plain & Reads). destruct prefix as [Track Inv].
  destruct (OpaqueService.simulate_cut [root] E save ge (Some reply) cfg here next
    V Plain Reads Track Inv (located E)) as (d & IR & _ & I & _).
  exists d. split; [exact IR|]. split; [exact I|].
  destruct IR as (e & (_ & _ & _ & _ & Bind) & ->). vm_compute in Bind. injection Bind as <-.
  vm_compute. repeat split.
Qed.
