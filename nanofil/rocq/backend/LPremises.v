(** The same three compiled files exercise the linked induction and the
    machine replay. The middle file still owns its local when it calls
    the last file, and the last file calls a registered helper. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import LData LMachine LIR LPath LRun LReady LocatedMemory SelectTerms SelectCrossEdge InitialCaps.
From Backend Require LocalNested LocalLinked SelectRuntime SelectLibraryLocals LocalRoot ImageViews ImageExtended.
Import ListNotations.
Local Open Scope Z_scope.

(** The loader can meet the reserve with both data objects present.
    The worker accounts for the largest budget in this image. *)
Example arena : LocalRoot.reserve files (ImageViews.constant w) first i.
Proof.
  destruct populated as (_ & Stable & _ & High & (_ & Align & End & Fit & _) & Sources & All & _ & Low).
  assert (Size : ImageExtended.bound files first = LIR.budget) by (vm_compute; reflexivity).
  unfold LocalRoot.reserve. rewrite Size. split; [exact High|]. split; [exact Align|].
  split; [exact End|]. split; [exact Fit|]. split; [exact Stable|]. split; [exact Low|].
  split; [intros j z; rewrite All; exact (proj1 Sources z)|exact Sources].
Qed.
(** Both global pointers satisfy the same environment check in each file. *)
Lemma canonical md : canonical_environment (mkGenv md globals free_res).
Proof.
  split.
  - intros s r [E|[E|[]]]; injection E as <- <-; vm_compute; easy.
  - intros x m r t Bytes Free a. rewrite (proj1 (free_res_retention _ _ _ _ Free)). apply Bytes.
Qed.
(** Each compiled link resolves to a body in one of the three files. *)
Lemma targets : LocalNested.targets files links.
Proof.
  intros ge n dst f. unfold links. destruct (name_eqb n (fn_name paint)); [|destruct (name_eqb n (fn_name wrapfn)); [|discriminate]];
    intros [= <- <-]; (split; [first [exists k; reflexivity|exists j; reflexivity]|]);
    (split; [vm_compute; reflexivity|]); (split; [now left|]); split; [reflexivity|apply canonical|reflexivity|apply canonical].
Qed.
(** The second call starts after the worker has saved the first pointer. *)
Lemma inputs : LocalNested.input files ga ws [WPtr p;WPtr q] m0 /\ LocalNested.input files gb ps [WPtr q] mw.
Proof.
  destruct populated as (R & _ & _ & _ & _ & Start & All & _).
  split.
  - split; [exact (SelectRuntime.initial_bytes _ _ _ R)|]. split; [exact (proj2 (SelectRuntime.initial_regions _ _ _ R))|].
    split; [intros i z; rewrite All; exact (proj1 Start z)|]. split; [exact Start|].
    split; [repeat constructor; vm_compute; easy|reflexivity].
  - split.
    + apply store_bound. change (canonical_memory (allocated m0 (local_req 8) lo)).
      apply allocated_memory. exact (SelectRuntime.initial_bytes _ _ _ R).
    + split; [intros b r F; change (object_region b (mkRegion cell (lo+8) Stack Live :: m_regions m0) = Some r) in F; rows F; discriminate|].
      pose proof (sources mw eq_refl eq_refl) as S.
      split; [intros i z; rewrite All; exact (proj1 S z)|]. split; [exact S|].
      split; [repeat constructor; vm_compute; easy|exact I].
Qed.
(** The nested return preserves the local, and the outer return preserves the globals. *)
Example survives cs : SelectLibraryLocals.scoped cs mw m73 /\ ImageExtended.identities files out.
Proof.
  split.
  - exact (proj2 (LocalLinked.protected_rows _ _ _ _ _ _ _ _ targets (proj2 inputs) crossing) cs).
  - exact (proj1 (proj2 (LocalLinked.keeps_sources _ _ _ _ _ _ _ _ targets (proj1 inputs) wrapper))).
Qed.
