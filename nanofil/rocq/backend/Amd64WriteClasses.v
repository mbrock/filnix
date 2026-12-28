(** The allocator scans the class table in increasing
    order of temporary number. Numbering a proof adds a
    final entry. The register candidates stay the same
    because the allocator ignores proof entries. *)

From Stdlib Require Import List String Bool ZArith Lia FMapFacts SetoidList.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout Regs Amd64Survives
  Amd64Patch Amd64PatchFuse Amd64PatchBlocks Amd64Overlay Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64TwinWords Amd64TwinFuse Amd64TwinPlan Amd64TwinBlocks
  Amd64WriteChecks Amd64WriteFuse Amd64WritePlan Amd64WriteNumbers.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Module OrderedClasses := FMapFacts.OrdProperties ZMap.


Lemma equal_entries {T} (xs ys : list (Z * T)) :
  eqlistA (@OrderedClasses.O.eqke T) xs ys -> xs = ys.
Proof.
  intro Same. induction Same as [|[k x] [l y] xs ys Same _ IH]; [reflexivity|].
  destruct Same as [Keys Values]. cbn in Keys, Values. now subst.
Qed.

Lemma last_entry {T} (m : ZMap.t T) next x :
  (forall k, next <= k -> ZMap.find k m = None) ->
  ZMap.elements (ZMap.add next x m) = ZMap.elements m ++ [(next,x)].
Proof.
  intro Above. apply equal_entries. apply OrderedClasses.elements_Add_Above.
  - intros k [v Here]. apply ZF.find_mapsto_iff in Here.
    change (k < next). destruct (Z_lt_ge_dec k next); [assumption|].
    rewrite Above in Here by lia. discriminate.
  - intro. reflexivity.
Qed.

Lemma appended_class cm next :
  (forall k, Z.of_nat next <= k -> ZMap.find k cm = None) ->
  ZMap.elements (zmap_add_nat next A cm) = ZMap.elements cm ++ [(Z.of_nat next,A)].
Proof. apply last_entry. Qed.

Lemma proof_candidates choices k va wm acc :
  collect_eligible_weighted (choices ++ [(k,A)]) va wm acc =
  collect_eligible_weighted choices va wm acc.
Proof.
  revert acc. induction choices as [|[key cl] xs IH]; intro acc; [reflexivity|].
  cbn [app collect_eligible_weighted].
  destruct (_ && _); [destruct (_ >? 0)|]; apply IH.
Qed.

(** ## The validator sees the same problem

    A missing class prevents an assignment, and so
    does the proof class. Adding that class cannot make
    a previously absent temporary eligible. This holds
    for every proposed register map. *)

Lemma classes_with_proof cm next els :
  ZMap.find (Z.of_nat next) cm = None ->
  classes_eligible els (zmap_add_nat next A cm) = classes_eligible els cm.
Proof.
  intro Absent. unfold zmap_add_nat.
  induction els as [|[key r] els Tail]; [reflexivity|].
  cbn [classes_eligible]. destruct (Z.eq_dec key (Z.of_nat next)) as [->|Other].
  - rewrite ZF.add_eq_o by reflexivity. now rewrite Absent.
  - rewrite ZF.add_neq_o by lia. now rewrite Tail.
Qed.

Theorem validate_with_proof cm next params blocks rm :
  ZMap.find (Z.of_nat next) cm = None ->
  valid_alloc (zmap_add_nat next A cm) params blocks rm =
    valid_alloc cm params blocks rm.
Proof.
  intro Absent. unfold valid_alloc. now rewrite classes_with_proof.
Qed.

Theorem allocate_with_proof cm next va params blocks :
  (forall k, Z.of_nat next <= k -> ZMap.find k cm = None) ->
  allocate_regs (zmap_add_nat next A cm) va params blocks =
    allocate_regs cm va params blocks.
Proof.
  intro Above. unfold allocate_regs.
  rewrite (appended_class _ _ Above), proof_candidates.
  destruct (take_candidates_acc _ _ _ _) as [km [|first rest]]; [reflexivity|].
  destruct (rblock_liveness _ _) as [[[lin lout] across]|]; [|reflexivity].
  destruct (build_intervals_blocks _ _ _ _ _ _ _ _ _ _ _) as [[points calls] polls].
  rewrite validate_with_proof; [reflexivity|now apply Above].
Qed.

(** ## Numbering the later stores

    We can now remove proof entries one at a time.
    The two pointer identifiers and the original choices
    of physical registers survive every step. *)

Lemma same_validator st :
  proof_extension st ->
  let '(_,cm,_,_) := st in
  forall params blocks rm,
  valid_alloc cm params blocks rm = valid_alloc twin_cm params blocks rm.
Proof.
  intro More. induction More as [|tm cm ns next i Prev IH]; intros params blocks rm; [reflexivity|].
  destruct (extension_facts _ Prev) as (_ & _ & _ & _ & Above & _).
  rewrite validate_with_proof; [apply IH|now apply Above].
Qed.

Theorem proof_allocation st :
  proof_extension st ->
  let '(_,cm,_,_) := st in
  forall va params blocks,
  allocate_regs cm va params blocks = allocate_regs twin_cm va params blocks.
Proof.
  intro More. induction More as [|tm cm ns next i Prev IH]; intros va params blocks; [reflexivity|].
  destruct (extension_facts _ Prev) as (_ & _ & _ & _ & Above & _).
  rewrite allocate_with_proof by exact Above. apply IH.
Qed.
