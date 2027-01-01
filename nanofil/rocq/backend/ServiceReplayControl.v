(** The callee takes a jump and enters a second block after the service
    writes the heap. The named caller receives the value from that block. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Validate Walk Identity
  Single Machine Steps ExternalCalls ExternalMachine IRNotation.
From Backend Require Import Regs Amd64Machine Gimso Located LocatedAllocation LocatedLive LocatedNeed
  LocatedSharedCaps SelectLiveness OpenIR OpenLocated OpenReplay LinkedIR.
From Backend Require Import OpaqueService ServiceLink ServiceReplay ReplayWitness ServiceControl.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition worker := ir_fn{ "export" "send"(P %"p", W %"x") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"p";
    rawcall %"r" : W = %"q"(W %"x") => goto poll "done";
  @"done": => ret %"r"
} }.
Definition program := [IFunc worker].
Definition g := mkEnvironment program [] free_res None [4096].
Definition layout := OpenLocated.layout_of program.
Definition pm := lo_place layout worker.
Definition jump := JGoto (Poll (TAtom "done")).
Definition event1 := ReturnAt 4096 (operand reply) (label reply) (dest reply) (args reply) [] jump
  (actual reply) (answer reply) written.
Definition entry := mkFrame worker (fr_env initial) [] None (Enter (TAtom "entry") None).
Definition before := mkConfig (mkFrame worker (fr_env (c_frame cfg)) [] None (source event1)) [] heap (-2).
Definition at_call := mkLConfig (placed (c_frame before) homes) [] heap (-2).
Definition updated := fun h => match h with HReg HRbx => CNarrow 42 | _ => homes h end.
Definition resumed := mkLConfig (mkLFrame worker updated [] None (target event1)) [] written (-2).
Definition entered := mkLConfig (mkLFrame worker updated [] None (Enter (TAtom "done") (Some (TAtom "entry")))) [] written (-2).
Definition done := mkLConfig (mkLFrame worker updated [] None (Exec (TAtom "done") [] (branch reply))) [] written (-3).

Lemma valid_worker : checked_module program /\ plain_module program /\ no_dropped_reads program.
Proof.
  split; [vm_compute; repeat split|]. split.
  - intros f [Eq|[]]. injection Eq as <-. vm_compute. reflexivity.
  - intros f pl rc bs b i [Eq|[]]. injection Eq as <-. intros _ _ _ [<-|[<-|[]]]; [intros [<-|[<-|[]]]; exact I|intros []].
Qed.

Lemma fit : objects_fit (m_regions heap).
Proof.
  intros b r. cbn [heap m_regions object_region]. destruct (oid_eqb _ b) eqn:H; [|discriminate].
  apply oid_eqb_eq in H. injection 1 as <-. subst b. vm_compute. split; discriminate.
Qed.

Lemma reply_step : lstep_with [root] no_import save g layout (Some event1) at_call resumed.
Proof.
  exists homes,homes,updated,(put (TAtom "r") (WInt 42) (view pm homes)).
  split; [apply loses_same|]. split.
  - split; [vm_compute; repeat split|]. split; [vm_compute; reflexivity|]. split.
    + split; [reflexivity|]. split; [eexists; reflexivity|]. split; [eexists; reflexivity|].
      exists 13. repeat split.
    + split; [exact bounded|vm_compute; reflexivity].
  - split; [apply loses_same|]. split; [|reflexivity]. split.
    + intros n k Listed. vm_compute in Listed. destruct Listed as [Eq|[Eq|[Eq|[Eq|[]]]]];
        injection Eq as <- <-; intros [Def|Changed]; try reflexivity.
      * destruct Def as [Bad|[]]. discriminate.
      * exfalso. apply Changed. reflexivity.
    + intros [r| | ] Keep; try reflexivity. destruct r; try reflexivity.
      exfalso. apply (Keep (TAtom "r") W); vm_compute; tauto.
Qed.

Lemma continuation : lstep g layout resumed entered /\ lstep g layout entered done.
Proof.
  split.
  - eapply lstep_local with (s0 := updated) (s1 := updated) (s2 := updated)
      (c' := config_of layout entered); try apply loses_same; try reflexivity.
    + apply step_next. reflexivity.
    + split; [|intros; reflexivity]. intros n k Listed [Def|Changed]; [contradiction|exfalso; apply Changed; reflexivity].
  - eapply lstep_local with (s0 := updated) (s1 := updated) (s2 := updated)
      (c' := config_of layout done); try apply loses_same; try reflexivity.
    + apply step_next. reflexivity.
    + split; [|intros; reflexivity]. intros n k Listed [Def|Changed]; [contradiction|exfalso; apply Changed; reflexivity].
Qed.

Definition first := mkConfig entry [] heap (-1).
Definition check := mkConfig (mkFrame worker (fr_env entry) [] None
  (Exec (label reply) (b_insts (hd (mkBlock (TAtom "entry") [] [] JRetVoid) (fn_blocks worker))) jump)) [] heap (-2).

Lemma prefix_ready R : path [root] save R g [] first before /\ tracked program before /\
  invariant needed layout program before at_call /\ justified g program before.
Proof.
  destruct valid_worker as (V & Plain & Reads).
  assert (One : step_rel g first check) by (apply step_next; reflexivity).
  assert (Two : step_rel g check before) by (apply step_next; reflexivity).
  assert (Run : path [root] save R g [] first before).
  { eapply join with (left:=[]) (right:=[]) (d:=check); apply single,core; assumption. }
  split; [exact Run|]. split.
  - refine (history _ _ _ program g _ _ _ (proj1 V) Plain eq_refl Run _).
    split; [constructor|exact (entry_history program worker ([fn;WInt 13],[fn;WInt 13]) entry
      (proj1 V) Plain (or_introl eq_refl) eq_refl)].
  - split.
    + eapply LocatedLive.linked with (D := fun n => In n [TAtom "p";TAtom "x";TAtom "q"]);
        [now left|constructor| |intros n H; cbn in *; tauto|].
      * eapply exec_ready with (b := hd (mkBlock (TAtom "entry") [] [] JRetVoid) (fn_blocks worker)) (k := 1%nat);
          try reflexivity; [cbn; lia|].
        split; [discriminate|]. intros n s d [Eq|[Eq|[Eq|[Eq|[]]]]];
          injection Eq as <- <- <-; vm_compute; intuition discriminate.
      * intros n [N _]. destruct N as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity.
    + refine (justified_step no_import g program check before V eq_refl (open_core _ _ _ _ Two)
        (persists_refl heap) fit fit _).
      refine (justified_step no_import g program first check V eq_refl (open_core _ _ _ _ One)
        (persists_refl heap) fit fit _).
      exact (justified_entry g program worker [fn;WInt 13] entry heap (-1) V (or_introl eq_refl) eq_refl).
Qed.

(** The result overwrites the register that held the argument. The
    allocated continuation must read 42 there, while the IR keeps both
    bindings. Only the service emits an event. *)
Example crossing_replayed (L : links) caller : L caller (fn_name worker) = Some (g,worker) ->
  depth [root] save L 1 [(g,heap,event1)] caller site [fn;WInt 13] heap (Ret (WInt 42)) written /\
  load_bytes written 64 4 = 13.
Proof.
  intro Link. split; [|reflexivity].
  pose (R := depth [root] save L 0).
  destruct valid_worker as (V & Plain & Reads).
  destruct (prefix_ready R) as (Run & T & I & J).
  destruct (advance [root] save R g (Some event1) before at_call resumed V Plain Reads T I J
    reply_step (persists_same heap written eq_refl) fit fit) as (a & A & Ta & Ia & Ja).
  destruct (advance [root] save R g None a resumed entered V Plain Reads Ta Ia Ja
    (located_core _ _ _ _ _ (proj1 continuation)) (persists_refl written) fit fit) as (b & B & Tb & Ib & Jb).
  destruct (advance [root] save R g None b entered done V Plain Reads Tb Ib Jb
    (located_core _ _ _ _ _ (proj2 continuation)) (persists_refl written) fit fit) as (d & D & Td & Id & Jd).
  destruct (observe needed layout g d done (needed_layout _ (proj1 V) Plain Reads) (proj1 V) Id)
    as [[[_ [Locals _]] [Stack [Memory _]]] Final].
  cbn [depth]. unfold ServiceLink.extend. change (site_name site) with (fn_name worker). rewrite Link.
  split; [reflexivity|]. split; [reflexivity|].
  exists [fn;WInt 13],None,entry,(-1),d,(Ret (WInt 42)).
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split.
  - eapply join with (left:=[]) (right:=[(g,heap,event1)]); [exact Run|].
    eapply join with (left:=[(g,heap,event1)]) (right:=[]) (d:=a); [exact (single _ _ _ _ _ _ _ A)|].
    eapply join with (left:=[]) (right:=[]) (d:=b); apply single; assumption.
  - split; [inversion Stack; reflexivity|]. split.
    + apply Final. exists updated. split; [apply loses_same|reflexivity].
    + rewrite Locals,Memory. split; reflexivity.
Qed.
