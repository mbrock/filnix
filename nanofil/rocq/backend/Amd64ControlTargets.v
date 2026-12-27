(** A jump into the middle of a [[check]] can bypass the
    instructions that justify an access. We count references
    to each label across the entire procedure, including one
    reference for the function entry. The emitted access must
    account for every reference to its internal labels.

    For example, a pointer load has two branches to the label
    where it reads the address. If the procedure has at most
    two references to that label, neither the entry point nor
    a third branch can reach the read from outside the load. *)

From Stdlib Require Import String Ascii List Bool PeanoNat Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Layout Amd64ProcedureLoop Amd64LoopPredecessor
  Amd64LoopGuard Amd64LoopPointerEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Counting references

    The first pass records each branch target in a map.
    We relate each lookup to a count over the list of lines
    so that we can split the count at an instruction boundary. *)

Definition target_refs (name : string) (counts : nmap nat) :=
  match nm_find (TAtom name) counts with Some n => n | None => 0 end.

Definition note_target (counts : nmap nat) (name : string) :=
  nm_add (TAtom name) (S (target_refs name counts)) counts.

Definition note_line (counts : nmap nat) (l : line) :=
  match branch_target l with
  | Some name => note_target counts name
  | None => counts
  end.

Definition target_table code entry :=
  fold_left note_line code (note_target nm_empty entry).

Definition reference name l :=
  match branch_target l with
  | Some target => if String.eqb name target then 1 else 0
  | None => 0
  end.

Fixpoint references name code :=
  match code with
  | [] => 0
  | l :: rest => reference name l + references name rest
  end.

Lemma references_app name xs ys :
  references name (xs ++ ys) = references name xs + references name ys.
Proof. induction xs; cbn [references app]; lia. Qed.

Local Lemma target_increment name target counts :
  target_refs name (note_target counts target) =
    (if String.eqb name target then 1 else 0) + target_refs name counts.
Proof.
  unfold note_target, target_refs. rewrite nm_find_add.
  change (name_eqb (TAtom name) (TAtom target)) with (String.eqb name target).
  destruct (String.eqb name target) eqn:Same; [|reflexivity].
  now apply String.eqb_eq in Same as ->.
Qed.

Local Lemma references_fold name code counts :
  target_refs name (fold_left note_line code counts) =
    target_refs name counts + references name code.
Proof.
  revert counts. induction code as [|l code IH]; intros counts.
  - cbn [fold_left references]. lia.
  - cbn [fold_left references]. rewrite IH. unfold note_line, reference.
    destruct (branch_target l); [rewrite target_increment|]; lia.
Qed.

Lemma target_table_spec code entry name :
  target_refs name (target_table code entry) =
    (if String.eqb name entry then 1 else 0) + references name code.
Proof.
  unfold target_table. rewrite references_fold, target_increment.
  unfold target_refs. rewrite nm_find_empty. lia.
Qed.

(** ## Recognizing the labels

    The second pass checks the counts at the internal labels
    of local checks and pointer transfers. Their names contain
    a double dot and end in a tag. We check any label with
    this spelling, even if a different instruction emitted it. *)

Fixpoint has_marker s :=
  match s with
  | EmptyString => false
  | String c rest =>
      match rest with
      | EmptyString => false
      | String d _ =>
          (Ascii.eqb c "."%char && Ascii.eqb d "."%char) || has_marker rest
      end
  end.

Fixpoint final_tag s :=
  match s with
  | EmptyString => None
  | String c rest =>
      match final_tag rest with
      | Some tag => Some tag
      | None => if Ascii.eqb c "."%char then Some rest else None
      end
  end.

Definition tag_limit tag :=
  match tag with
  | "localok" | "nolower" | "haveaux" => Some 1
  | "have" | "nobarrier" => Some 2
  | "localfail" => Some 3
  | _ => None
  end.

Definition target_limit name :=
  if has_marker name then
    match final_tag name with
    | Some tag => tag_limit tag
    | None => None
    end
  else None.

Local Lemma has_marker_app prefix suffix :
  has_marker suffix = true -> has_marker (prefix ++ suffix)%string = true.
Proof.
  induction prefix as [|c prefix IH]; [exact (fun H => H)|].
  intros Found. specialize (IH Found).
  cbn [String.append has_marker]. destruct (prefix ++ suffix)%string; [discriminate|].
  rewrite IH. apply orb_true_r.
Qed.

Local Lemma final_tag_app prefix suffix tag :
  final_tag suffix = Some tag -> final_tag (prefix ++ suffix)%string = Some tag.
Proof.
  induction prefix as [|c prefix IH]; [exact (fun H => H)|].
  intros Found. cbn [String.append final_tag]. now rewrite IH.
Qed.

Lemma local_label_limit cx b index tag :
  final_tag ("." ++ tag)%string = Some tag ->
  target_limit (local_label cx b index tag) = tag_limit tag.
Proof.
  intros Tag. unfold target_limit, local_label.
  rewrite has_marker_app by (do 3 apply has_marker_app; reflexivity).
  rewrite (final_tag_app _ _ tag) by (do 5 apply final_tag_app; exact Tag).
  reflexivity.
Qed.

Definition check_definition counts l :=
  match l with
  | Label (LSym name) =>
      match target_limit name with
      | Some bound => target_refs name counts <=? bound
      | None => true
      end
  | _ => true
  end.

Definition checked_targets code entry :=
  forallb (check_definition (target_table code entry)) code.

Lemma checked_references code entry name bound :
  checked_targets code entry = true ->
  In (label name) code ->
  target_limit name = Some bound ->
  (if String.eqb name entry then 1 else 0) + references name code <= bound.
Proof.
  unfold checked_targets. rewrite forallb_forall.
  intros Checked Here Limit. specialize (Checked (label name) Here).
  cbn [check_definition label] in Checked. rewrite Limit, target_table_spec in Checked.
  now apply Nat.leb_le.
Qed.

(** ## Accounting for every reference

    A sequence protects its labels if its own branches meet
    the limit for each one. The count over the surrounding
    procedure then leaves no reference for an outside branch
    or for the procedure entry. *)

Definition protected_labels body :=
  forall name, In (label name) body ->
    exists bound, target_limit name = Some bound /\ bound <= references name body.

Definition protected_region body :=
  (exists op size args, nth_error body 0 = Some (Ins op size args)) /\
  protected_labels body.

Local Lemma zero_references name code pc l :
  references name code = 0 ->
  nth_error code pc = Some l -> branch_target l <> Some name.
Proof.
  revert pc. induction code as [|a code IH]; intros [|pc] Count At; try discriminate.
  - cbn [references] in Count. injection At as ->.
    intros Target. unfold reference in Count. rewrite Target, String.eqb_refl in Count. lia.
  - cbn [references] in Count. exact (IH pc ltac:(lia) At).
Qed.

Lemma private_targets code entry pre body post :
  code = pre ++ body ++ post ->
  checked_targets code entry = true ->
  protected_labels body ->
  forall name, In (label name) body ->
    entry <> name /\
    forall pc l, nth_error code pc = Some l -> branch_target l = Some name ->
      List.length pre <= pc < List.length pre + List.length body.
Proof.
  intros -> Check Protected name Here.
  destruct (Protected _ Here) as [bound [Limit Full]].
  assert (Member : In (label name) (pre ++ body ++ post))
    by (apply in_or_app; right; apply in_or_app; now left).
  pose proof (checked_references _ _ _ _ Check Member Limit) as Total.
  rewrite !references_app in Total. split.
  - intros ->. rewrite String.eqb_refl in Total. lia.
  - intros pc l Line Target.
    destruct (Nat.lt_ge_cases pc (List.length pre)) as [Before|After].
    + rewrite nth_error_app1 in Line by exact Before.
      exfalso. exact (zero_references name pre pc l ltac:(lia) Line Target).
    + rewrite nth_error_app2 in Line by exact After.
      destruct (Nat.lt_ge_cases (pc-List.length pre) (List.length body)) as [Inside|Later];
        [lia|].
      rewrite nth_error_app2 in Line by exact Later.
      exfalso. exact (zero_references name post _ l ltac:(lia) Line Target).
Qed.

Local Lemma split_body (body code : list line) :
  (forall j l, nth_error body j = Some l -> nth_error code j = Some l) ->
  exists post, code = body ++ post.
Proof.
  revert code. induction body as [|l body IH]; intros code Here.
  - now exists code.
  - pose proof (Here 0 _ eq_refl) as At. destruct code; [discriminate|].
    injection At as ->. destruct (IH code (fun j => Here (S j))) as [post ->].
    now exists post.
Qed.

Lemma region_parts code lo body :
  placed_at code lo body -> protected_region body ->
  exists pre post, List.length pre = lo /\ code = pre ++ body ++ post.
Proof.
  intros Here ((op & size & args & Head) & _).
  assert (Len : lo < List.length code).
  { apply nth_error_Some. specialize (Here 0 _ Head). rewrite Nat.add_0_r in Here. congruence. }
  destruct (split_body body (skipn lo code)) as [post Eq].
  { intros j l At. rewrite nth_error_skipn. now apply Here. }
  exists (firstn lo code),post. split.
  - rewrite length_firstn. lia.
  - rewrite <- Eq. symmetry. apply firstn_skipn.
Qed.

(** ## The procedure entry and jumps

    The region ends just before the instruction following the
    sequence. A jump to its last label can reach that instruction,
    so the protected interval includes that destination. *)

Local Lemma inside_label pre body post name hi :
  let lo := List.length pre in
  hi <= S (lo + List.length body) ->
  enters_inside (pre ++ body ++ post) lo hi name = true ->
  In (label name) body.
Proof.
  intros lo End. unfold enters_inside.
  destruct (label_pc _ _) eqn:Target; [|discriminate].
  unfold interior, lo. rewrite andb_true_iff, !Nat.ltb_lt.
  destruct (label_pc_source _ _ _ Target) as [pc [-> Line]]. intros Range.
  rewrite nth_error_app2, nth_error_app1 in Line by lia.
  exact (nth_error_In _ _ Line).
Qed.

Local Lemma internal_edges code lo hi start lines :
  (forall pc l name, nth_error lines pc = Some l ->
    branch_target l = Some name -> enters_inside code lo hi name = true ->
    lo <= start + pc < hi) ->
  check_edges code lo hi start lines = true.
Proof.
  revert start. induction lines as [|l lines IH]; intros start Safe; [reflexivity|].
  cbn [check_edges]. apply andb_true_iff. split.
  - destruct (branch_target l) as [name|] eqn:Target; [|reflexivity].
    destruct (enters_inside _ _ _ _) eqn:Inside; [|apply orb_true_r].
    specialize (Safe 0 l name eq_refl Target Inside).
    rewrite orb_false_r, andb_true_iff, Nat.leb_le, Nat.ltb_lt. lia.
  - apply IH. intros pc op name Line Target Inside.
    specialize (Safe (S pc) op name Line Target Inside). lia.
Qed.

Theorem checked_region_entry code entry lo hi body :
  checked_targets code entry = true ->
  placed_at code lo body ->
  protected_region body ->
  lo + List.length body <= hi <= S (lo + List.length body) ->
  single_entry code entry lo hi = true.
Proof.
  intros Checked Here Region [Start End].
  destruct (region_parts _ _ _ Here Region) as (pre & post & <- & Code).
  destruct Region as [(op & size & args & First) Protected].
  pose proof (private_targets _ _ _ _ _ Code Checked Protected) as Private.
  specialize (Here 0 _ First). rewrite Nat.add_0_r in Here.
  unfold single_entry. rewrite Here. apply andb_true_iff. split.
  - apply negb_true_iff. destruct (enters_inside _ _ _ _) eqn:Inside; [|reflexivity].
    rewrite Code in Inside. exfalso.
    exact (proj1 (Private _ (inside_label _ _ _ _ _ End Inside)) eq_refl).
  - apply internal_edges. intros pc l name Line Target Inside. rewrite Code in Inside.
    pose proof (proj2 (Private _ (inside_label _ _ _ _ _ End Inside)) _ _ Line Target). lia.
Qed.

Theorem checked_single_entry code entry lo body :
  checked_targets code entry = true ->
  placed_at code lo body ->
  protected_region body ->
  single_entry code entry lo (S (lo + List.length body)) = true.
Proof.
  intros Checked Here Region.
  eapply checked_region_entry; [exact Checked|exact Here|exact Region|lia].
Qed.
