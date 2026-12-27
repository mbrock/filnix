(** A pointer store saves the shadow array address in a
    frame slot before the optional call to the collector.
    The code then reloads the array and computes a byte
    offset. We track the array's object through these
    instructions, including both paths past the call. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64AuditLines Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditSpans Amd64AuditShadowLayout Amd64AuditDecode
  Amd64AuditDerefPlan Amd64AuditRegisters Amd64AuditEffect Amd64AuditEffectProof
  Amd64AuditTransfer Amd64AuditCheck Amd64AuditWriteLayout Amd64AuditWritePrefix.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The array and its index

    We record the input register that supplied the
    destination root. The last state requires the
    machine's actual index register to contain the
    difference between its two pointer registers. *)

Inductive array_track :=
| Untracked
| TestedArray (root : gpr)
| SavedArray (root : gpr) (d : Z)
| ReloadedArray (root : gpr)
| CopiedAddress (root : gpr)
| IndexedArray (root : gpr).

Definition array_in w storage root v :=
  get_reg S64 RDX v = array_base storage (root_word w root).

Definition saved_array a w storage root d v :=
  -stack_depth a <= d /\ d+8 <= 0 /\
  read_at S64 (bytes v) (sp w + d) = array_base storage (root_word w root).

Definition indexed_array w storage root v :=
  array_in w storage root v /\
  get_reg S64 R8 v = wrap S64 (get_reg S64 RAX v - get_reg S64 RCX v).

Definition tracks a w storage state v :=
  match state with
  | Untracked => True
  | TestedArray root => array_in w storage root v /\ flags v ZF = false
  | SavedArray root d => saved_array a w storage root d v
  | ReloadedArray root => array_in w storage root v
  | CopiedAddress root =>
      array_in w storage root v /\ get_reg S64 R8 v = get_reg S64 RAX v
  | IndexedArray root => indexed_array w storage root v
  end.

Definition frame_stable a w v t :=
  forall x, sp w - stack_depth a <= x < sp w -> bytes t x = bytes v x.

Lemma saved_stable a w storage root d v t :
  saved_array a w storage root d v -> frame_stable a w v t ->
  saved_array a w storage root d t.
Proof.
  intros (Lo & Hi & Word) Kept. split; [exact Lo|]. split; [exact Hi|].
  rewrite <- Word. apply read_at_agree. intros i Range.
  apply Kept. cbn in Range. lia.
Qed.

(** ## Saving and recovering the array

    A stack write supplies its exact displacement from
    the entry stack pointer. For a reload we check that
    the effective address has that same origin. *)

Definition saved_by op :=
  match op with
  | Ordinary (IStore S64 RDX addr) => Some addr
  | _ => None
  end.

Definition loaded_by op :=
  match op with
  | Ordinary (ILoad S64 addr RDX) => Some addr
  | _ => None
  end.

Lemma saved_by_sound op addr :
  saved_by op = Some addr -> op = Ordinary (IStore S64 RDX addr).
Proof.
  destruct op; try discriminate. destruct i; try discriminate.
  destruct z,r; try discriminate. now injection 1 as <-.
Qed.

Lemma loaded_by_sound op addr :
  loaded_by op = Some addr -> op = Ordinary (ILoad S64 addr RDX).
Proof.
  destruct op; try discriminate. destruct i; try discriminate.
  destruct z,d; try discriminate. now injection 1 as <-.
Qed.

Lemma capture_array a w storage k root d v t op addr :
  array_in w storage root v -> saved_by op = Some addr ->
  stored_word op v t -> frame_change a w k v t op (Some d) ->
  saved_array a w storage root d t.
Proof.
  intros Word Store Stored (other & width & Mode & Lo & Hi & At).
  apply saved_by_sound in Store as ->. injection Mode as <- <-.
  split; [exact Lo|]. split; [exact Hi|].
  rewrite <- At. exact (eq_trans Stored Word).
Qed.

Lemma recover_array rt h a w storage k root d v op addr act t :
  well_placed a w -> holds_all a w k v -> saved_array a w storage root d v ->
  loaded_by op = Some addr ->
  has_origin (Origin RSP d) (address_origin (words k) addr) = true ->
  audit_step rt h op v = Some (act,t) -> array_in w storage root t.
Proof.
  intros Layout (_ & Regs & _) (Lo & Hi & Word) Load Slot Step.
  apply loaded_by_sound in Load as ->. apply has_origin_eq in Slot.
  pose proof (address_origin_sound _ _ _ _ _ Regs Slot) as At.
  change (effective_address addr v = wrap S64 (sp w + d)) in At.
  pose proof (stack_extent _ _ Layout). pose proof (stack_top _ _ Layout).
  rewrite wrap_small in At by lia.
  cbn [audit_step step] in Step. destruct (accessible _ _ _) in Step; [|discriminate].
  injection Step as _ <-. unfold array_in.
  rewrite get_set_reg_same by reflexivity. rewrite wrap_small by apply read_at_range.
  now rewrite At.
Qed.

(** ## Computing the byte offset

    The copy and subtraction form the index. Subsequent
    moves can change the source words freely as long as
    they preserve the array address, the index and the
    primary pointer pair. *)

Definition copy_address := Ordinary (IMov S64 (SReg RAX) R8).
Definition subtract_lower := Ordinary (IBinary BSub S64 (SReg RCX) R8).

Definition address_registers := [RAX;RCX;RDX;R8].

Definition keeps_index op :=
  match op with
  | Ordinary i =>
      forallb (fun r => negb (existsb (gpr_eqb r) (writes i))) address_registers
  | _ => false
  end.

Lemma keeps_index_sound rt h w storage root v op act t :
  indexed_array w storage root v -> keeps_index op = true ->
  audit_step rt h op v = Some (act,t) -> indexed_array w storage root t.
Proof.
  intros [Array Index] Keep Step. destruct op; try discriminate Keep.
  cbn [audit_step] in Step. destruct (step _ _ _) as [u|] eqn:Run; [|discriminate].
  injection Step as _ <-.
  assert (Kept : forall r, In r address_registers -> get_reg S64 r u = get_reg S64 r v).
  { intros r Selected. unfold get_reg. rewrite (step_frame _ _ _ _ _ Run); [reflexivity|].
    apply (proj1 (forallb_forall _ _) Keep) in Selected.
    apply negb_true_iff in Selected. intro Changed.
    assert (IsWritten : existsb (gpr_eqb r) (writes i) = true).
    { apply existsb_exists. exists r. split; [exact Changed|now apply gpr_eqb_eq]. }
    congruence. }
  unfold indexed_array, array_in. rewrite !Kept by (unfold address_registers; simpl; auto).
  exact (conj Array Index).
Qed.

Lemma copied_address rt h a w storage root v act t :
  array_in w storage root v -> audit_step rt h copy_address v = Some (act,t) ->
  tracks a w storage (CopiedAddress root) t.
Proof.
  intros Array Step. injection Step as _ <-.
  split; [exact Array|]. rewrite get_set_reg_same by reflexivity.
  rewrite wrap_small by apply get_reg_range. symmetry. apply get_set_reg_other. discriminate.
Qed.

Lemma subtracted_address rt h a w storage root v act t :
  tracks a w storage (CopiedAddress root) v ->
  audit_step rt h subtract_lower v = Some (act,t) ->
  indexed_array w storage root t.
Proof.
  intros [Array Address] Step. injection Step as _ <-.
  split; [exact Array|]. rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
  change (wrap S64 (wrap S64 (get_reg S64 R8 v - get_reg S64 RCX v)) =
          wrap S64 (get_reg S64 RAX v - get_reg S64 RCX v)).
  now rewrite wrap_wrap, Address.
Qed.
