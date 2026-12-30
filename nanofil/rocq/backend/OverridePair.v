(** We prove memory safety for one two-file image with one redirected
    call. The caller owns each access it attempts or the IR authorizes
    it, and the same holds for the callee. The caller actually returns
    nine at line 43. We have no general proof that linked images
    satisfy the instruction obligations in [ImageSafety.rows]. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64ProcedureLoop
  Gimso SelectRuntime SelectRep SelectRebind SelectRetained SelectContext SelectFramed SelectFramedSafety
  SelectImportPacket SelectImport SelectCrossEntry SelectCrossProtect SelectCrossEdge SelectCrossLinks
  SelectNine SelectStubExample SelectLinkExample SelectCrossRun SelectCrossImage SelectCrossCut SelectCrossExample
  SelectCrossPair FunctionImage OverrideExample OverrideSites OverrideLinks.
From Backend Require LinkedIR ImageSafety SelectReturn SelectFamilies SelectDriver OverrideEntries OverrideBranch OverrideOutside.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Theorem pair_safe : safe_execution pair locate units relocate (ImageViews.constant shared) SelectCrossPair.lookup source_id call.
Proof.
  pose proof (OverrideEntries.rows OverrideBranch.branch OverrideOutside.outside) as Rows.
  assert (Free : external_free pair locate units relocate) by (intros j Need; contradiction (no_free j Need)).
  assert (Static : forall j, needs_dynamic (program (pair j)) = false) by
    (intro j; destruct (either_file j) as [->| ->]; reflexivity).
  refine (ImageSafety.safe_on pair locate units relocate (ImageViews.constant shared) SelectCrossPair.lookup source_id call (fun _ => true)
    (fun i _ => fixed_files i) Rows
    _ _ (fun i _ => Static i) environments layout linked_pair (fun i _ => Free i) (fun i _ => external_value pair locate _ i (no_external_data i))
    (fun i _ => services i) (fun i _ => linked i) OverrideSites.initial eq_refl).
  - repeat split; reflexivity.
  - intros i _. destruct (files_good i) as (V & [P [R _]] & C & E). exact (conj V (conj (conj P R) (conj C E))).
Qed.

Fixpoint outer (rest : list (@suspended 2)) i c := match rest with
  | [] => i = source_id /\ c = call
  | f :: tail => outer tail (owner f) (parent f) end.

Lemma original log rest i j D c : explains pair locate units (ImageViews.constant shared) SelectCrossPair.lookup source_id call log rest i j D c ->
  outer rest j c.
Proof. intro Why. induction Why; [now split|exact IHWhy|exact IHWhy|exact IHWhy|exact IHWhy|exact IHWhy]. Qed.

Theorem safe_return : exists log u v,
  reaches pair locate relocate source_id call log source_id 43 u /\
  step pair locate relocate source_id 43 (quiet 0 43) (Ins "ret" None []) u =
    Some (done (Procedure (Returned 0)),v) /\ returned log source_id 43 v /\
  exists ir, ir_reaches (LinkedIR.E_link SelectCrossPair.lookup) SelectStubExample.env call ir /\
    forall access, amd64_attempts caller 43 u access ->
      owns FileCall.owned caller_rt code call ir u access \/ capability_permits ir access.
Proof.
  destruct direct_return as (_ & _ & _ & _ & log & u & v & Run & At & Step & Result).
  destruct (pair_safe _ _ _ _ Run) as (_ & _ & (rest & i & D & c & Why) & All).
  destruct (All _ _ _ _ Why) as (Final & _ & Safe).
  destruct (Final _ _ _ _ _ _ At Step) as [-> _].
  exists log,u,v. split; [exact Run|]. split; [exact Step|]. split; [exact Result|].
  destruct (original _ _ _ _ _ _ Why) as [-> ->]. destruct Safe as (ir & Reach & Access). exists ir. split; [exact Reach|].
  intros x Touch. destruct (Access _ Touch) as [[Own|Other]|Cap]; [left; left|left; now right|now right].
  destruct Own as [S|[T|[[_ Param]|Rest]]]; [now left|right; now left|right; right; now left|right; right; now right].
Qed.
