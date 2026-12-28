(** A procedure occupies part of a larger assembly file. We
    prove that a machine starting at its entry label stays
    within that part, even if a loop runs forever or an
    instruction faults.

    An accepted control table rules out falling off the
    end of the procedure. Unique labels across the whole
    file make every branch select the same target as it
    would in the procedure alone. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Labels Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopPredecessor Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditControl Amd64AuditABIRun Amd64AuditX87.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Positions in the whole file

    The runner counts all lines, including directives and
    labels. Adding the size of the preceding pieces to a
    local position gives the position of the same line in
    the complete file. *)

Lemma piece_line (before code after : list line) off :
  off < List.length code ->
  nth_error (before ++ code ++ after) (List.length before + off) = nth_error code off.
Proof.
  intro Inside. rewrite nth_error_app2 by lia.
  replace (List.length before + off - List.length before) with off by lia.
  now rewrite nth_error_app1.
Qed.

(** A prefix cannot change a jump in the procedure
    when it defines none of the procedure's labels.
    No condition on the suffix is necessary. *)
Definition separated_piece before code :=
  forall target, In target (symbolic_labels code) -> ~ In target (symbolic_labels before).

Lemma unique_separation before code after :
  unique_labels (before ++ code ++ after) = true -> separated_piece before code.
Proof.
  intros Unique target Member. apply avoids_labels.
  apply (unique_target _ _ _ Unique). rewrite symbolic_labels_app. apply in_or_app. now left.
Qed.

Lemma extend_lookup code after entry pc :
  label_pc code entry = Some pc -> label_pc (code ++ after) entry = Some pc.
Proof.
  revert pc. induction code as [|l code IH]; intros pc Found; [discriminate|].
  cbn [app label_pc] in *. destruct (seek entry l); [|exact Found].
  destruct (label_pc code entry) eqn:Here; [|discriminate].
  now rewrite (IH _ eq_refl).
Qed.

Lemma prefix_lookup before code entry pc :
  avoids entry before = true -> label_pc code entry = Some pc ->
  label_pc (before ++ code) entry = Some (List.length before + pc).
Proof.
  unfold avoids. induction before as [|l before IH]; [intros _; trivial|].
  cbn [app List.length Nat.add forallb label_pc]. rewrite andb_true_iff.
  intros [First Tail] At. rewrite (IH Tail At).
  destruct l as [[|name]| | |]; try reflexivity.
  apply negb_true_iff in First. cbn [seek]. now rewrite First.
Qed.

Lemma separate_label before code after entry pc :
  separated_piece before code -> label_pc code entry = Some pc ->
  label_pc (before ++ code ++ after) entry = Some (List.length before + pc).
Proof.
  intros Separate Found. apply prefix_lookup; [|now apply extend_lookup].
  apply avoids_labels, Separate.
  destruct (label_pc_source _ _ _ Found) as (i & _ & At).
  apply nth_error_split in At as (pre & more & -> & _).
  rewrite symbolic_labels_app. apply in_or_app. right. now left.
Qed.

Lemma piece_label before code after entry pc :
  unique_labels (before ++ code ++ after) = true -> label_pc code entry = Some pc ->
  label_pc (before ++ code ++ after) entry = Some (List.length before + pc).
Proof. intro Unique. exact (separate_label _ _ _ _ _ (unique_separation _ _ _ Unique)). Qed.

Lemma separate_successor before code after pos dst next :
  separated_piece before code ->
  next_pc code pos dst = Some next ->
  next_pc (before ++ code ++ after) (List.length before + pos) dst =
    Some (List.length before + next).
Proof.
  intros Separate Next. destruct dst as [entry|].
  - exact (separate_label before code after entry next Separate Next).
  - injection Next as <-. unfold next_pc, resume_pc. now rewrite Nat.add_succ_r.
Qed.

Lemma piece_successor before code after pos dst next :
  unique_labels (before ++ code ++ after) = true ->
  next_pc code pos dst = Some next ->
  next_pc (before ++ code ++ after) (List.length before + pos) dst =
    Some (List.length before + next).
Proof. intro Unique. exact (separate_successor _ _ _ _ _ _ (unique_separation _ _ _ Unique)). Qed.

(** ## Following the machine

    A choice of undefined flags can depend on both the
    instruction count and the line number. We translate
    the line number and leave the count unchanged. *)

Definition piece_choices (before : list line) (hs : nat -> nat -> havoc) :=
  fun tick pc => hs tick (List.length before + pc).

Definition piece_confined before code after entry :=
  forall rt hs s n pc v, arrives rt hs entry (before ++ code ++ after) s n pc v ->
  exists off, pc = List.length before + off /\ off < List.length code /\
    arrives rt (piece_choices before hs) entry code s n off v.

Theorem separate_piece_confined {A : Type} before code after entry (start : A)
    weaker transfer table :
  separated_piece before code ->
  check_control code entry start weaker transfer table = true ->
  piece_confined before code after entry.
Proof.
  intros Separate Checked rt hs s n pc v Visit.
  assert (Certified : forall n off v,
    arrives rt (piece_choices before hs) entry code s n off v ->
    exists pre, certified_line code weaker transfer table off pre = true).
  { intros tick off u Here.
    assert (Edges : transfer_preserves rt (piece_choices before hs) entry code s transfer
      (fun _ _ => True)) by (unfold transfer_preserves; intros; exact I).
    destruct (control_sound rt (piece_choices before hs) entry code s start weaker transfer table
      (fun _ _ => True) Checked I (fun _ _ _ _ _ => I) Edges _ _ _ Here)
      as (pre & _ & _ & Valid).
    now exists pre. }
  assert (InRange : forall n off v,
    arrives rt (piece_choices before hs) entry code s n off v -> off < List.length code).
  { intros tick off u Here. destruct (Certified _ _ _ Here) as (pre & Valid).
    apply nth_error_Some. unfold certified_line in Valid.
    destruct (nth_error code off); discriminate. }
  induction Visit as [pc Entry|n pc u name Visit IH Line|
      n pc u name suffix args dst v next Visit IH Line Step Next].
  - unfold check_control in Checked. rewrite !andb_true_iff in Checked.
    destruct Checked as ((_ & Edge) & _).
    destruct (label_pc code entry) as [off|] eqn:Start; [|discriminate].
    rewrite (separate_label before code after _ _ Separate Start) in Entry. injection Entry as <-.
    pose proof (ArriveEntry rt (piece_choices before hs) entry code s _ Start) as Here.
    exists off. exact (conj eq_refl (conj (InRange _ _ _ Here) Here)).
  - destruct IH as (off & -> & Inside & Here).
    rewrite piece_line in Line by exact Inside.
    pose proof (ArriveLabel _ _ _ _ _ _ _ _ _ Here Line) as At.
    exists (S off). split; [now rewrite Nat.add_succ_r|exact (conj (InRange _ _ _ At) At)].
  - destruct IH as (off & -> & Inside & Here).
    rewrite piece_line in Line by exact Inside.
    destruct (Certified _ _ _ Here) as (pre & Valid).
    destruct (certified_instruction _ _ _ _ _ _ _ _ _ Valid Line)
      as (op & post & Decode & _ & Edges).
    pose proof Step as Run. rewrite (audit_decode_sound _ _ _ _ _ Decode) in Run.
    specialize (Edges dst (continues_to _ _ _ _ _ _ Run)).
    destruct (next_pc code off dst) as [target|] eqn:To; [|discriminate].
    rewrite (separate_successor _ _ _ _ _ _ Separate To) in Next. injection Next as <-.
    pose proof (ArriveNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Line Step To) as At.
    exists target. exact (conj eq_refl (conj (InRange _ _ _ At) At)).
Qed.

Theorem checked_piece_confined {A : Type} before code after entry (start : A)
    weaker transfer table :
  unique_labels (before ++ code ++ after) = true ->
  check_control code entry start weaker transfer table = true ->
  piece_confined before code after entry.
Proof.
  intros Unique Checked.
  exact (separate_piece_confined _ _ _ _ _ _ _ _ (unique_separation _ _ _ Unique) Checked).
Qed.

(** ## Lifting guarantees to the whole file

    A visit has the same machine and the same instruction
    in the two runs. Thus the original proofs of memory
    safety, register restoration and x87 stack depth apply
    at the new positions. *)

Lemma piece_abi before code after entry a :
  piece_confined before code after entry ->
  procedure_abi a code entry ->
  procedure_abi a (before ++ code ++ after) entry.
Proof.
  intros Confined Safe w rt hs Layout Contract n pc v Visit.
  destruct (Confined _ _ _ _ _ _ Visit) as (off & -> & Inside & Here).
  destruct (Safe _ _ _ Layout Contract _ _ _ Here) as (Valid & At).
  split; [exact Valid|]. intros name suffix args Line.
  rewrite piece_line in Line by exact Inside. exact (At _ _ _ Line).
Qed.

Lemma piece_x87 before code after entry budget helpers :
  piece_confined before code after entry ->
  procedure_x87 budget helpers code entry ->
  procedure_x87 budget helpers (before ++ code ++ after) entry.
Proof.
  intros Confined Safe s rt hs Space Contract n pc v Visit.
  destruct (Confined _ _ _ _ _ _ Visit) as (off & -> & Inside & Here).
  destruct (Safe _ _ _ Space Contract _ _ _ Here) as (Valid & At).
  split; [exact Valid|]. intros name suffix args Line.
  rewrite piece_line in Line by exact Inside. exact (At _ _ _ Line).
Qed.

(** ## Comparing complete runs

    Each position in the trace changes by the length of
    the preceding code. The sequence of machines, the
    final machine and the reason for stopping are identical.
    The equality also covers missing results, including
    faults and exhausted fuel. *)

Definition shifted_result (before : list line) (result : procedure_result) :=
  match result with
  | None => None
  | Some (why,t,trace) =>
      Some (why,t,map (fun '(pc,u) => ((Z.of_nat (List.length before) + pc)%Z,u)) trace)
  end.

Local Lemma piece_run_at {A : Type} before code after entry (start : A)
    weaker transfer table rt hs :
  unique_labels (before ++ code ++ after) = true ->
  check_control code entry start weaker transfer table = true ->
  forall fuel tick pc pre u,
    nth_error table pc = Some (Some pre) ->
    run_at fuel rt hs (before ++ code ++ after) tick (List.length before + pc) u =
    shifted_result before (run_at fuel rt (piece_choices before hs) code tick pc u).
Proof.
  intros Unique Checked. induction fuel as [|fuel IH]; intros tick pc pre u Slot; [reflexivity|].
  pose proof (certified_at _ _ _ _ _ _ _ _ Checked Slot) as Valid.
  assert (SomeLine : exists l, nth_error code pc = Some l).
  { unfold certified_line in Valid. destruct (nth_error code pc); [eauto|discriminate]. }
  destruct SomeLine as [l At]. cbn [run_at].
  rewrite piece_line by (apply nth_error_Some; rewrite At; discriminate). rewrite At.
  destruct l as [[|name]|fixed|op suffix args|dir]; try reflexivity.
  - pose proof (certified_label _ _ _ _ _ _ _ Valid At) as Edge.
    destruct (edge_accepted _ _ _ _ Edge) as (k & Next & _).
    specialize (IH tick _ _ u Next). rewrite Nat.add_succ_r in IH. exact IH.
  - destruct (certified_instruction _ _ _ _ _ _ _ _ _ Valid At)
      as (i & post & Decode & _ & Edges).
    unfold piece_choices at 1.
    destruct (procedure_step rt _ _ _) as [[[dst|exit] v]|] eqn:Step; [| |reflexivity].
    + pose proof Step as Run. rewrite (audit_decode_sound _ _ _ _ _ Decode) in Run.
      specialize (Edges dst (continues_to _ _ _ _ _ _ Run)).
      destruct (next_pc code pc dst) as [next|] eqn:To; [|discriminate].
      destruct (edge_accepted _ _ _ _ Edges) as (k & Next & _).
      rewrite (piece_successor _ _ _ _ _ _ Unique To).
      cbn [next_tick]. rewrite (IH (S tick) _ _ v Next), Nat2Z.inj_add.
      destruct (run_at _ _ _ _ _ _ _) as [[[why t] trace]|]; reflexivity.
    + now rewrite Nat2Z.inj_add.
Qed.

Definition piece_runs before code after entry :=
  forall fuel rt hs s,
    run_loop fuel rt hs entry (before ++ code ++ after) s =
    shifted_result before (run_loop fuel rt (piece_choices before hs) entry code s).

Theorem checked_piece_runs {A : Type} before code after entry (start : A)
    weaker transfer table :
  unique_labels (before ++ code ++ after) = true ->
  check_control code entry start weaker transfer table = true ->
  piece_runs before code after entry.
Proof.
  intros Unique Checked fuel rt hs s.
  assert (Local : unique_labels code = true).
  { rewrite unique_labels_spec in Unique |- *. rewrite !symbolic_labels_app in Unique.
    apply NoDup_app_remove_l in Unique. now apply NoDup_app_remove_r in Unique. }
  assert (Reach : checked_edge weaker table start (label_pc code entry) = true).
  { unfold check_control in Checked. rewrite !andb_true_iff in Checked. tauto. }
  unfold run_loop. rewrite Unique, Local.
  destruct (label_pc code entry) as [pc|] eqn:Entry; [|discriminate].
  rewrite (piece_label _ _ _ _ _ Unique Entry).
  destruct (edge_accepted _ _ _ _ Reach) as (pre & Slot & _).
  exact (piece_run_at _ _ _ _ _ _ _ _ _ _ Unique Checked _ _ _ _ _ Slot).
Qed.
