(** A successful bounds check can end a block without
    performing a load or store. The next line can be a
    label. We let the control checker recognize a check
    on the incoming edge, before comparing the facts
    required at that label.

    The checker obtains each destination position from
    the table index. A jump to a later use still has to
    justify the permission at its own destination. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditWorld
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditClaims Amd64AuditCheck
  Amd64AuditControl Amd64AuditRun Amd64AuditSpans Amd64AuditABI Amd64AuditABIRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Numbering the rows

    Each occupied row receives its position in the
    listing. Supplying the table gives the compiler no
    control over these numbers. We prove that a lookup
    at a position always returns that position. *)

Definition numbered_row := (nat * knowledge)%type.

Fixpoint number_rows pc (rows : list (option knowledge)) : list (option numbered_row) :=
  match rows with
  | [] => []
  | k :: tail => option_map (pair pc) k :: number_rows (S pc) tail
  end.

Lemma number_rows_length pc rows :
  List.length (number_rows pc rows) = List.length rows.
Proof.
  revert pc. induction rows; intro pc; cbn [number_rows List.length]; auto.
Qed.

Lemma number_rows_append pc rows more :
  number_rows pc (rows ++ more) =
  number_rows pc rows ++ number_rows (pc + List.length rows) more.
Proof.
  revert pc. induction rows as [|k rows IH]; intro pc.
  - now rewrite Nat.add_0_r.
  - cbn [app number_rows List.length]. now rewrite IH, Nat.add_succ_r.
Qed.

Lemma number_rows_at base rows i :
  nth_error (number_rows base rows) i =
  option_map (option_map (pair (base + i))) (nth_error rows i).
Proof.
  revert base i. induction rows as [|k rows IH]; intros base [|i]; try reflexivity.
  - now rewrite Nat.add_0_r.
  - cbn [number_rows nth_error]. now rewrite IH, Nat.add_succ_r.
Qed.

(** ## Comparing the incoming facts

    The ordinary comparison is enough when the previous
    instruction supplies all the facts. If it falls short,
    the checker can also use the existing proof about checks
    immediately preceding a visit. *)

Definition arrive_with a code cx (post want : numbered_row) :=
  weaker (snd post) (snd want) ||
  weaker (learn a code (fst want) cx (snd post)) (snd want).

Definition numbered_transfer a code cx pc (pre : numbered_row) op :=
  option_map (pair pc) (abi_transfer a code cx pc (snd pre) op).

Definition arrival_table a code entry cx rows :=
  check_control code entry (0,starts) (arrive_with a code cx)
    (numbered_transfer a code cx) (number_rows 0 rows).

Lemma arrival_comparison a code entry cx w rt hs rows tick pc pre post v :
  well_placed a w ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error (number_rows 0 rows) pc = Some (Some pre) ->
  holds_all a w (snd post) v ->
  arrive_with a code cx post pre = true ->
  holds_all a w (snd pre) v.
Proof.
  intros Layout Visit At Known Accept.
  rewrite number_rows_at in At. destruct (nth_error rows pc) as [[k|]|]; try discriminate.
  injection At as <-. unfold arrive_with in Accept. apply orb_true_iff in Accept.
  destruct Accept as [Ordinary|Learned].
  - exact (weaker_sound _ _ _ _ _ Known Ordinary).
  - exact (weaker_sound _ _ _ _ _ (learn_sound _ _ _ _ _ _ _ _ _ _ _ Layout Visit Known) Learned).
Qed.


Lemma numbered_preserves a code entry cx w rt hs :
  well_placed a w -> poll_contract a w rt ->
  transfer_preserves rt hs entry code (initial w)
    (numbered_transfer a code cx) (fun k => holds_all a w (snd k)).
Proof.
  intros Layout Contract tick pc v pre l op post dst t Visit At Decode Known Step Effect.
  pose proof (with_saves_preserves _ _ _ _ _ _ _ Layout
    (edge_safe a w rt hs entry code cx Layout Contract)) as Edges.
  unfold numbered_transfer in Step.
  destruct (abi_transfer a code cx pc (snd pre) op) as [k|] eqn:Checked; [|discriminate].
  injection Step as <-. exact (Edges _ _ _ _ _ _ _ _ _ Visit At Decode Known Checked Effect).
Qed.

(** ## Safety at every visit

    The procedure theorem covers each attempted memory
    operation, including the attempt that stops a run.
    Returns also have to restore the saved registers and
    the caller's stack. *)

Theorem arrival_table_sound a code entry cx rows :
  arrival_table a code entry cx rows = true -> procedure_abi a code entry.
Proof.
  intros Checked w rt hs Layout Contract tick pc v Visit.
  destruct (control_induction_at rt hs entry code (initial w) (0,starts)
    (arrive_with a code cx) (numbered_transfer a code cx) (number_rows 0 rows)
    (fun k => holds_all a w (snd k)) (audit_decode_sound rt) Checked
    (starts_sound a w)
    (fun n i post pre st => arrival_comparison _ _ _ _ _ _ _ _ _ _ _ _ _ Layout)
    (numbered_preserves _ _ _ _ _ _ _ Layout Contract) tick pc v Visit)
    as (pre & Slot & Known & Line).
  split; [exact (proj1 Known)|]. intros name suffix args At.
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line At)
    as (op & post & Decode & Accepted & _).
  unfold numbered_transfer in Accepted.
  destruct (abi_transfer a code cx pc (snd pre) op) as [k|] eqn:Decision; [|discriminate].
  destruct (with_saves_inv _ _ _ _ _ Decision) as (Saved & next & Step & _).
  split.
  - destruct (approved_step _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Visit Known Step)
      as (stack & learned & All & Permit & _).
    exact (checked_attempt _ _ _ _ _ _ _ _ _ Layout Contract All Decode Permit).
  - intros target t. rewrite (audit_decode_sound rt (hs tick pc) _ _ _ Decode).
    exact (checked_return _ _ _ _ _ _ _ _ _ Known Saved).
Qed.


(** ## Retaining the ordinary certificates

    Numbering changes neither the instructions nor their
    transfers. A proof for an ordinary table therefore
    carries over. We also allow the destination table to
    change when every old edge still supplies its target. *)

Definition arrival_edge a code cx rows k dst :=
  checked_edge (arrive_with a code cx) (number_rows 0 rows) (0,k) dst.

Definition arrival_rows a code cx table pc rows :=
  check_rows code (arrive_with a code cx) (numbered_transfer a code cx)
    (number_rows 0 table) pc (number_rows pc rows).

Lemma arrival_edge_at a code cx rows k i :
  arrival_edge a code cx rows k (Some i) =
    (checked_edge weaker rows k (Some i) ||
     checked_edge weaker rows (learn a code i cx k) (Some i)).
Proof.
  unfold arrival_edge, checked_edge. rewrite number_rows_at.
  destruct (nth_error rows i) as [[pre|]|]; reflexivity.
Qed.

Lemma ordinary_edge a code cx rows k dst :
  checked_edge weaker rows k dst = true -> arrival_edge a code cx rows k dst = true.
Proof.
  destruct dst as [i|]; [|discriminate].
  rewrite arrival_edge_at. intro Old. now rewrite Old.
Qed.

Lemma numbered_line a code cx pc k l post targets :
  line_transfer (abi_transfer a code cx) pc k l = Some (post,targets) ->
  line_transfer (numbered_transfer a code cx) pc (pc,k) l = Some ((pc,post),targets).
Proof.
  destruct l; cbn [line_transfer]; try discriminate.
  - destruct s; try discriminate. intro E. now injection E as <- <-.
  - unfold numbered_transfer. cbn [snd].
    destruct (audit_decode _) as [inst|]; [|discriminate].
    destruct (abi_transfer _ _ _ _ _ inst); [|discriminate].
    intro E. now injection E as <- <-.
Qed.

Lemma carry_line a code cx old table pc k :
  (forall post dst, checked_edge weaker old post dst = true ->
     arrival_edge a code cx table post dst = true) ->
  certified_line code weaker (abi_transfer a code cx) old pc k = true ->
  certified_line code (arrive_with a code cx) (numbered_transfer a code cx)
    (number_rows 0 table) pc (pc,k) = true.
Proof.
  intros Carry. unfold certified_line.
  destruct (nth_error code pc) as [l|]; [|discriminate].
  destruct (line_transfer (abi_transfer a code cx) pc k l)
    as [[post targets]|] eqn:Step; [|discriminate].
  rewrite (numbered_line _ _ _ _ _ _ _ _ Step).
  rewrite !forallb_forall. intros Edges dst Here.
  specialize (Carry post _ (Edges dst Here)). unfold arrival_edge in Carry.
  destruct (next_pc code pc dst) as [i|]; [|exact Carry].
  unfold checked_edge in *. destruct (nth_error (number_rows 0 table) i) as [[row|]|];
    exact Carry.
Qed.

Lemma carry_rows a code cx old table pc rows :
  (forall post dst, checked_edge weaker old post dst = true ->
     arrival_edge a code cx table post dst = true) ->
  check_rows code weaker (abi_transfer a code cx) old pc rows = true ->
  arrival_rows a code cx table pc rows = true.
Proof.
  intro Carry. revert pc. induction rows as [|[k|] rows IH]; intro pc; [reflexivity| |].
  - cbn [check_rows]. unfold arrival_rows. cbn [number_rows option_map check_rows].
    destruct (certified_line _ _ _ _ _ _) eqn:Line; [|discriminate].
    rewrite (carry_line _ _ _ _ _ _ _ Carry Line). apply IH.
  - apply IH.
Qed.

Theorem ordinary_arrival a code entry cx rows :
  abi_table a code entry cx rows = true ->
  arrival_table a code entry cx rows = true.
Proof.
  unfold abi_table, arrival_table, check_control. rewrite !andb_true_iff, number_rows_length.
  intros [[Size Start] Body]. split.
  - split; [exact Size|]. exact (ordinary_edge _ _ _ _ _ _ Start).
  - exact (carry_rows _ _ _ _ _ _ _ (ordinary_edge a code cx rows) Body).
Qed.
