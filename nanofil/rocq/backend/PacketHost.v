(** The sender returns to the host after the variadic call. We check
    that it restores the host's registers and leaves the copied
    arguments in the heap that the IR describes. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  SelectStack SelectMap SelectFramedSafety FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime
  PacketPlacement PacketSpace PacketLinks PacketFirst PacketStates PacketFacts PacketScan.
From Backend Require PacketRoot SelectLibrary SelectIndirectLink.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import PacketReplay PacketInputs PacketHeld PacketSurvive PacketDelivery PacketIR Amd64NativeHeap.
From Backend Require SelectRetained SelectGenericSend SelectFramed OpenIR LinkedRows.
From Backend Require Import PacketAccounts PacketPost PacketRestore PacketReceive PacketResident PacketSeed.
From Backend Require SelectFileExit SelectInv SelectReturn.
From Stdlib Require Import Relations.
Definition at_exit hs h := match file_step (addr A) h 64 (Ins "ret" None []) (state 261 hs) with
  | Some (_,v) => v | None => input end.
Definition sender_frame : Semantics.frame.
Proof. let z := eval vm_compute in (call_frame sender [null]) in lazymatch z with Some ?x => exact x end. Defined.
Definition source := mkConfig sender_frame [] m (-1).
Definition sent := match Semantics.step (env A) source with Semantics.Next d => d | _ => source end.
Definition resume := resume_external sent site (fr_env sender_frame) t.
Lemma host_run : OpenIR.open_reachable E (env A) source resume /\ final (env A) resume RetVoid.
Proof.
  split; [|reflexivity]. eapply rt_trans with (y:=sent); [apply rt_step,OpenIR.open_core,step_next; reflexivity|]. apply rt_step. unfold resume. eapply OpenIR.open_return with (xs:=xs) (o:=RetVoid).
  - left. repeat split.
  - reflexivity.
  - exact (proj1 accepted).
  - reflexivity.
Qed.
Lemma no_chain s o a b : ~ frame_chain s 0 o a b.
Proof. intro H. induction H; contradiction. Qed.
Lemma terminal hs h : PacketRoot.result E shared (env A) first (Returned 0) (at_exit hs h) RetVoid t.
Proof.
  set (s := at_exit hs h).
  assert (Low : low_check s = true) by (vm_compute; reflexivity).
  assert (Fix : fixed s) by (apply checked; [vm_compute; reflexivity|intros x; reflexivity]).
  assert (Rest : SelectFramed.restored first 0 s).
  { split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    split; [intros reg [<-|[<-|[<-|[<-|[<-|[]]]]]]|]; vm_compute; reflexivity. }
  assert (Words : forall K ro, FileCall.returned_words K ro t first 0 s RetVoid) by (intros; vm_compute; reflexivity).
  assert (Map : forall x, mapped s x = true) by (intros; reflexivity).
  assert (Limit : word_at s 128 = 131072) by (vm_compute; reflexivity).
  clearbody s.
  change (SelectFileExit.file_result E shared (env A) first (Returned 0) s RetVoid t). split.
  - split.
    + exists K0,ro0,arr0. split; [|apply Words].
      apply blank_heap; [exact (post_blank m eq_refl)|intros x X; apply Map| | |reflexivity|reflexivity].
      * intros x X. apply low_bytes; [exact Low|lia].
      * intros x X. rewrite (low_bytes _ Low x ltac:(lia)). rewrite <- (inside input x) by lia. apply cleared; exact X.
    + destruct Rest as (PC & SP & BP & Saved & Top). exact (conj PC (conj SP (conj BP (conj Saved (conj Top I))))).
  - intros j [= <-]. exists t. split; [|split; [exact fit|intros [|n a|ds] Eq; try discriminate Eq; now exists []]].
    exists sender_frame,(-1),resume,(kept F),(readonly F),(arrays F).
    split; [reflexivity|]. split; [lia|]. split; [exact (proj1 host_run)|]. split; [reflexivity|]. split; [exact (proj2 host_run)|].
    split; [exact I|]. split; [reflexivity|]. split; [intros n b Bad; contradiction|].
    split; [reflexivity|]. split; [exact Rest|]. split; [intros a b H; exact (False_rect _ (no_chain _ _ _ _ H))|].
    split; [split; [apply Words|exact I]|]. split.
    + constructor.
      * split; [intros x _; apply Map|]. split; [exact Fix|right]. split; [reflexivity|intros x X; apply low_bytes; [exact Low|lia]].
      * split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
      * intros g Bad. contradiction.
      * intros a Mapped Change. constructor; intros; contradiction.
      * intros n g flag. discriminate.
      * intros x P b obj Bad. contradiction.
      * split; [intros lw b flag|intros lw n]; intros (d & r0 & a & Bad & _); contradiction.
      * exact (metadata empty_frame _ _ (proj1 (proj2 initial)) Fix).
    + split; [reflexivity|]. split; [intros x _; apply Map|]. split; [exact Limit|]. split.
      * change (context_slots shared input (kept F) t s (stack s)). unfold context_slots. cbn zeta.
        pose proof (proj2 (proj2 (proj2 (proj2 Rest)))) as Top. change (top_link input s = 0) in Top. rewrite Top. split; [split; [now exists []|]|split; [|split]];
          intros a b H; exact (False_rect _ (no_chain _ _ _ _ H)).
      * split; [|intros Bad; change (2^47 <= 0) in Bad; lia].
        constructor; [intros x Bad|intros x cap Bad|intros x X b obj Bad|intros a b H|intros i Bad|intros b _ Bad]; try contradiction.
        exact (False_rect _ (no_chain _ _ _ _ H)).
Qed.
