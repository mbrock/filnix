(** The same caller and callee as in [SelectCrossExample.two_files]
    now share a link unit. The caller still emits a thunk, but the
    callee exports its name. The processor returns directly to the
    instruction after the caller's call. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Step Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectStubExample SelectLinkExample
  SelectCrossRun SelectCrossEdge SelectCrossLinks SelectCrossPair FunctionImage.
From Backend Require ImageBinding.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition units (_ : Fin.t 2) := O.
Definition symbol := "pizlonatedFI135_inner".
Definition locate x := match line_at caller x with
  | Some p => Some (source_id,p)
  | None => option_map (fun p => (leaf_id,p)) (line_at target x) end.
Definition relocate i name :=
  if Fin.eq_dec i source_id then
    if String.eqb name symbol then Some (address_of target 5) else symbol_address caller_rt name
  else symbol_address callee_rt name.

Lemma local_line i x p : line_at (addr (pair i)) x = Some p -> locate x = Some (i,p).
Proof.
  intro At. unfold locate. destruct (either_file i) as [->| ->].
  - change (line_at caller x = Some p) in At. now rewrite At.
  - pose proof (disjoint leaf_id source_id ltac:(discriminate) x p At) as Away.
    change (line_at caller x = None) in Away. change (line_at target x = Some p) in At.
    now rewrite Away,At.
Qed.

Lemma layout : placed pair locate units relocate.
Proof.
  split; [|intros; left; now apply local_line].
  intros x i p. unfold locate. destruct (line_at caller x) eqn:A.
  - intros [= <- <-]. exact A.
  - destruct (line_at target x) eqn:B; [|discriminate]. intros [= <- <-]. exact B.
Qed.

Lemma weak i name p : weak_entry pair i name p -> i = source_id /\ name = symbol /\ p = 136%nat.
Proof.
  intros (Member & _ & At).
  assert (Only : forall l, In l (code (pair i)) -> match l with
    | Dir (DWeak (LSym n)) => (if Fin.eq_dec i source_id then String.eqb n symbol else false)
    | _ => true end = true).
  { apply forallb_forall. destruct (either_file i) as [->| ->]; vm_compute; reflexivity. }
  specialize (Only _ Member). destruct (Fin.eq_dec i source_id) as [->|]; [|discriminate].
  apply String.eqb_eq in Only. subst name. vm_compute in At. now injection At as <-.
Qed.

Lemma redirects : overrides pair units source_id symbol leaf_id 5.
Proof.
  split; [discriminate|]. split; [reflexivity|]. split.
  - exists 136%nat. split; [|split; [|reflexivity]]; vm_compute; repeat first [left; reflexivity|right].
  - split; [|exists "pizlonatedFIP135_inner"; split; [|reflexivity]];
      vm_compute; repeat first [left; reflexivity|right].
Qed.

Lemma only_override i name j q : overrides pair units i name j q ->
  i = source_id /\ name = symbol /\ j = leaf_id /\ q = 5%nat.
Proof.
  intros (Ne & _ & (p & W) & _ & dst & Alias & At).
  destruct (weak _ _ _ W) as [-> [-> _]]. destruct (either_file j) as [->| ->]; [contradiction|].
  assert (Only : forall l, In l (code (pair leaf_id)) -> match l with
    | Dir (DSet (LSym n) (ELit (LSym t))) => negb (String.eqb n symbol) || String.eqb t "pizlonatedFIP135_inner"
    | _ => true end = true) by (apply forallb_forall; vm_compute; reflexivity).
  specialize (Only _ Alias). change (String.eqb dst "pizlonatedFIP135_inner" = true) in Only.
  apply String.eqb_eq in Only. subst dst. vm_compute in At. now injection At as <-.
Qed.

Lemma original_pair : ImageBinding.old_linked pair locate units relocate.
Proof.
  intros i name. unfold ImageBinding.original,relocate. destruct (Fin.eq_dec i source_id) as [->|Ne].
    + destruct (String.eqb_spec name symbol) as [->|Diff].
      * left. exists leaf_id,5%nat. split; [exact redirects|]. split.
        -- split; [reflexivity|]. intros j Other. apply (disjoint leaf_id j Other _ 5%nat). reflexivity.
        -- split; [reflexivity|]. intros k r H. exact (proj2 (proj2 (only_override _ _ _ _ H))).
      * right. split; [|reflexivity]. intros j q H. exact (Diff (proj1 (proj2 (only_override _ _ _ _ H)))).
    + right. split; [intros j q H; exact (Ne (proj1 (only_override _ _ _ _ H)))|].
      destruct (either_file i) as [->| ->]; [contradiction|reflexivity].
Qed.

Lemma linked_pair : image_linked pair locate units relocate.
Proof.
  apply ImageBinding.preserve; [exact original_pair|].
  intros i j name p q _ W _ No. destruct (weak _ _ _ W) as [-> [-> _]].
    elim (No _ _ redirects).
Qed.

(** The log records every transfer across files. In particular, the
    return skips the epilogue of the unused thunk. *)
Definition returned log i p v := i = source_id /\ p = 43%nat /\ get_reg S64 RDX v = 9 /\
  match log with
  | [back j k q t; into a r u b s] => j = leaf_id /\ k = source_id /\ q = 34%nat /\
      a = source_id /\ r = 33%nat /\ b = leaf_id /\ s = 5%nat /\
      get_reg S64 RSI u = 0 /\ get_reg S64 RDX t = 9
  | _ => False end.

Fixpoint follows (fuel : nat) log i p u : Prop := match fuel with
  | O => False
  | S n => match nth_error (code (pair i)) p with
    | Some (Label (LSym _)) => follows n log i (S p) u
    | Some (Ins op suf args) => forall h,
      match step pair locate relocate i p h (Ins op suf args) u with
      | Some (next j q change,v) => follows n (match change with Some e => e::log | None => log end) j q v
      | Some (done (Procedure (Returned x)),v) => x = 0 /\ returned log i p v
      | _ => False end
    | _ => False end end.

Definition complete := exists log u v,
  reaches pair locate relocate source_id call log source_id 43 u /\
  nth_error (code (pair source_id)) 43 = Some (Ins "ret" None []) /\
  step pair locate relocate source_id 43 (quiet 0 43) (Ins "ret" None []) u =
    Some (done (Procedure (Returned 0)),v) /\ returned log source_id 43 v.

Lemma finish n log i p u : reaches pair locate relocate source_id call log i p u ->
  follows n log i p u -> complete.
Proof.
  revert log i p u. induction n as [|n IH]; intros log i p u Run; cbn [follows]; [contradiction|].
  destruct (nth_error _ _) as [[name|fixed|op suf args|dir]|] eqn:At; try contradiction.
  - destruct name; try contradiction. intro Path. eapply IH; [eapply skip; eassumption|exact Path].
  - intro All. specialize (All (quiet 0 p)). destruct (step _ _ _ _ _ _ _ _) as [[[j q change|why] v]|] eqn:Step; try contradiction.
    + eapply IH; [eapply FunctionImage.execute; eassumption|exact All].
    + destruct why as [reason| | | | |]; try contradiction. destruct reason; try contradiction.
      destruct All as [E End]. subst. destruct End as (-> & -> & Result).
      change (Some (Ins "ret" None []) = Some (Ins op suf args)) in At. injection At as <- <- <-.
      exists log,u,v. split; [exact Run|]. split; [reflexivity|]. split; [exact Step|].
      exact (conj eq_refl (conj eq_refl Result)).
Qed.

Example direct_return : (forall i, good (pair i)) /\ placed pair locate units relocate /\
  image_linked pair locate units relocate /\ overrides pair units source_id symbol leaf_id 5 /\ complete.
Proof.
  split; [exact files_good|]. split; [exact layout|]. split; [exact linked_pair|]. split; [exact redirects|].
  refine (finish 42 [] source_id 5 input _ _).
  - apply begin_at. reflexivity.
  - vm_compute. repeat constructor.
Qed.
