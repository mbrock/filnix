(** The first read of a global address enters a compiled [[getter]]
    and returns the published address in both result registers. We
    replay that visit and prove safety for every execution of the
    same image, including the calls that acquire and release the lock. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Compiled Amd64AuditCompiler Regs Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectTerms SelectRep SelectRuntime
  SelectCrossEdge FunctionImage ImageViews SelectImportedExample ViewFiles ViewReady ViewCold
  LockHeap LockHelpers LockSites LockLinks LockReady.
From Backend Require ResolutionControl ImageEnvironment ImageLines ImageBuild DirectManifest DirectGrants
  Resolution Placement Ownership DirectSafety DirectGetter DirectProvider DirectNoLocals LibraryEmpty LibrarySafety.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import ColdPair.
From Backend Require ImageExtended DirectNoLocalsBuild DirectCursor LibraryGeneric ImageOrigin PacketRoot Amd64GetterCold.

(** The lock release needs the thread pointer and the cache state at
    its own call site. Check them on every path from the entry. *)
Definition guard i p v := if consumer i then (if Nat.eqb p 5 then v = cold else True) else
  (if Nat.eqb p 33 then reg64_at v RDI = 128 /\ 80 <= stack v /\ bytes v 40 = 1 /\ cache_pair v pair 0 else True).
Fixpoint path (fuel:nat) i p u : Prop := match fuel with
  | O => False
  | S n => guard i p u /\ match nth_error (code (files i)) p with
    | Some (Label (LSym _)) => path n i (S p) u
    | Some (Ins op suf args as l) => forall h,
      match step files locate relocate i p h l u with
      | Some (next j q _ ,v) => path n j q v
      | _ => True end
    | _ => False end end.
Local Ltac compute_closed := match goal with |- ?G => let T := eval vm_compute in G in
    assert (Checked : T) by (repeat constructor; discriminate); exact (Checked <: G) end.
Lemma begins : path 61 src 5 cold.
Proof. compute_closed. Qed.
Lemma follows c log i p v : call_label c = call_label origin -> call_machine c = cold ->
  reaches files locate relocate src c log i p v -> guard i p v.
Proof.
  intros Label Start Run. enough (exists n, path (S n) i p v) by (destruct H as [n [G _]]; exact G).
  induction Run as [p At|log i p u name Run [n [_ Tail]] At|log i p u op suf args h j q e v Run [n [_ Tail]] At Step].
  - rewrite Label in At. change (Some 5%nat = Some p) in At. injection At as <-. rewrite Start.
    exists 60%nat. exact begins.
  - rewrite At in Tail. destruct n; [contradiction|now exists n].
  - rewrite At in Tail. specialize (Tail h). rewrite Step in Tail. destruct n; [contradiction|now exists n].
Qed.

(** The replay records the transfer and return. Both cache words
    start at zero, so the caller cannot skip the getter. *)
Definition run := replay files locate relocate.
Definition trace (go : nat -> list (@event 2) -> Fin.t 2 -> nat -> machine -> option (list (@event 2) * Fin.t 2 * nat * machine)) := match go 17%nat [] src 5%nat cold with
  | Some ([],i,p,u) => i = src /\ p = 22%nat /\ cache_pair u pair 0 /\
    match go 19%nat [] src 22%nat u with
    | Some ([back a b k _; into x r _ y q],j,s,v) => j = src /\ s = 23%nat /\
       (a = dst /\ b = src /\ k = 23%nat /\ x = src /\ r = 22%nat /\ y = dst /\ q = 17%nat) /\
       published v pair /\ reg64_at v RAX = 64 /\ reg64_at v RDX = 64
    | _ => False end
  | _ => False end.
Lemma replayed : trace run.
Proof. compute_closed. Qed.
Definition result := exists u v z t, reaches files locate relocate src origin [] src 22 u /\ cache_pair u pair 0 /\
  reaches files locate relocate src origin [back dst src 23 z;into src 22 t dst 17] src 23 v /\
  published v pair /\ reg64_at v RAX = 64 /\ reg64_at v RDX = 64.
Lemma recorded go : trace go -> (forall n log i p u out j q v, reaches files locate relocate src origin log i p u ->
  go n log i p u = Some (out,j,q,v) -> reaches files locate relocate src origin out j q v) -> result.
Proof.
  unfold trace. intros Test Sound.
  destruct (go 17%nat [] src 5%nat cold) as [[[[[|e es] i] p] u]|] eqn:E; try contradiction.
  destruct Test as [-> [-> [Miss Test]]].
  assert (First : reaches files locate relocate src origin [] src 22 u) by
    (eapply Sound; [|exact E]; apply begin_at; reflexivity).
  destruct (go 19%nat [] src 22%nat u) as [[[[log j] s] v]|] eqn:F; [|contradiction].
  destruct log as [|[|a b k z] [|[x r t y q|] [|e es]]]; try contradiction.
  destruct Test as [-> [-> [(-> & -> & -> & -> & -> & -> & ->) Test]]].
  exists u,v,z,t. split; [exact First|]. split; [exact Miss|]. split; [eapply Sound; eassumption|exact Test].
Qed.
Example cold_return : result.
Proof. exact (recorded run replayed (replay_steps files locate relocate origin)). Qed.

(** Each call to the getter needs a contract for the provider's lock
    helpers. The path check supplies the facts for the release. *)
Lemma supply i D c : DirectCursor.called files locate units relocate views2 (DirectManifest.lookup raw views2 []) src origin i D c ->
  ready (W i D) (SelectCrossEdge.program (files i)) c -> DirectGetter.supply files locate relocate views2 i D c (provide i).
Proof.
  intros (log & rest & p & Path & Entry & Why) Ready n Pass. both i; [|discriminate].
  apply andb_true_iff in Pass as [_ Name]. apply term_eqb_eq in Name. subst n.
  right. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  destruct (proj1 (initial_call _ _ _ Ready)) as [[F|[]] (spec & u & Spec & Label & _)].
  injection F as F. rewrite <- F in Spec. change (Some spec1 = Some spec) in Spec. injection Spec as <-.
  change (call_label c = call_label origin) in Label. rewrite Label in Entry.
  change (Some 5%nat = Some p) in Entry. injection Entry as <-.
  assert (Start : call_machine c = cold) by exact (follows origin _ _ _ _ eq_refl eq_refl Path).
  assert (High : high (call_machine c)) by (rewrite Start; exact above).
  assert (DH : high_frame D).
  { destruct (registered_confined _ _ _ Ready) as (thread & _ & C). intros x P. specialize (C x P).
    change (private D x) in P. rewrite Start in C. unfold high in High. rewrite Start in High. lia. }
  intros k j q Check [Ne [Lab _]] [(b & _ & _ & Bad & _)|(g & [Copy _] & _)]; [discriminate|].
  apply only in Copy. subst k. both j; [contradiction|]. change (Some 17%nat = Some q) in Lab. injection Lab as <-.
  split; [exact (ColdPair.linked dst D DH)|].
  intros pc t a flag _ _ _ _ _ _ trace r name v m _ Reach At Names Hist Site Lock.
  split; [destruct Names as [<-|[<-|[]]]; reflexivity|]. split.
  2: { split; [exact High|]. unfold ImageOrigin.lender. destruct (PacketRoot.adapter c); exact High. }
  destruct Names as [<-|[<-|[]]].
  - left. split; [reflexivity|]. split; apply (low_map _ _ Hist); lia.
  - assert (Index : forallb (fun k => match nth_error (code (files dst)) k with
      | Some (Ins "call" _ [OPlt (LSym "filc_global_initialization_end")]) => Nat.eqb k 33 | _ => true end)
      (seq 0 (List.length (code (files dst)))) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=r) in Index; [rewrite At in Index; apply Nat.eqb_eq in Index|rewrite in_seq; split; [lia|apply nth_error_Some; congruence]].
    subst r. right. split; [reflexivity|exact (follows c _ _ _ _ Label Start Reach)].
Qed.
Theorem safe : ImageExtended.safe_extended files locate units relocate views2 (DirectManifest.lookup raw views2 []) src origin.
Proof.
  refine (DirectNoLocalsBuild.supplied symbols 0 source lines points 2 accepted (fun _ _ => None) helpers
    ResolutionControl.same patch [] views2 [] src origin _ _ _ _ services (ColdPair.linked src empty_frame _) fixed _ globals _
    (proj1 (stack_laws src empty_frame origin LockReady.admitted above)) maps
    (DirectGrants.guarded _ _ _ _ _ routed) _ LibraryEmpty.empty provide _ _ _).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - intros r i b flag [<-|[]] _ Bad. discriminate.
  - intros x Bad. contradiction.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - intros i D o site b xs m p u F thread d name j q _ [Bad _]. change (DirectManifest.imports_at raw views2 [] i (ExternalMachine.site_name site) = Some b) in Bad.
    unfold DirectManifest.imports_at in Bad. destruct (find_fn _ _); discriminate.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - intros i D c Called _ Ready. split; [exact (supply i D c Called Ready)|]. intros x _ _. split; [|discriminate].
    intros _ n sig d args _ Miss. unfold LibraryGeneric.check. rewrite Miss. discriminate.
Qed.
