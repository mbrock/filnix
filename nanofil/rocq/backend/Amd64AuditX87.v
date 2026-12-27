(** A long double passes through the x87 stack on its way
    from one memory location to another. We check that a
    procedure has room for every load and uses its own
    words for every store. The caller can leave values on
    the stack. The procedure must return them unchanged.

    We count the words above the caller's stack. Both
    paths into a join must give the same count, including
    paths that go around a loop. A call or an exit must
    find the count back at zero. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Labels Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64X87
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditControl Amd64AuditLast.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Counting temporary words

    The budget tells the checker how many free slots the
    caller promises. The transfer rejects a load when all
    those slots are in use. It rejects a store when only
    the caller's words remain. *)

Definition x87_change budget k (write : bool) :=
  if write then match k with O => None | S n => Some n end
  else if Nat.ltb k budget then Some (S k) else None.

Definition x87_depth budget helpers (_ : nat) k op :=
  match op with
  | Extended write _ => x87_change budget k write
  | Invoke name =>
      if existsb (String.eqb name) helpers && Nat.eqb k 0 then Some k else None
  | Return | Overflow | Fail => if Nat.eqb k 0 then Some k else None
  | _ => Some k
  end.

(** The search proposes a count for each reachable line.
    The final check requires exact agreement on every edge,
    even if the search stopped after a single pass. *)
Definition audit_x87 rounds budget helpers code entry :=
  let transfer := x87_depth budget helpers in
  Nat.leb budget 8 &&
  check_control code entry 0 Nat.eqb transfer
    (infer_table rounds code entry 0 Nat.eqb transfer Nat.min).

(** ## What the count means

    The words above the caller's stack are all eighty bits
    wide. We never need to inspect any value the caller left
    below them. A returning helper must preserve those values. *)

Definition x87_prefix s budget k v :=
  k <= budget /\
  exists words, List.length words = k /\
    Forall (fun n => (0 <= n < 2 ^ 80)%Z) words /\ x87 v = words ++ x87 s.

Definition x87_contract helpers rt :=
  forall name v t, In name helpers -> call_helper rt name v = Some t -> x87 t = x87 v.

(** A store has a top word above the caller's values. A
    load has a free slot. In either case the mapping of
    the ten operand bytes decides whether the step succeeds. *)
Definition x87_ready s v (write : bool) :=
  if write then exists word rest, (0 <= word < 2 ^ 80)%Z /\
    x87 v = word :: rest ++ x87 s /\ x87_room (rest ++ x87 s) = true
  else x87_room (x87 v) = true.

Definition x87_attempt s rt h l v :=
  (forall write a, audit_decode l = Some (Extended write a) ->
    x87_ready s v write /\
    if x87_mapped (effective_address a v) v then
      exists t, procedure_step rt h l v = Some (Continue None,t)
    else procedure_step rt h l v = None) /\
  (forall name, audit_decode l = Some (Invoke name) -> x87 v = x87 s) /\
  (forall why t, procedure_step rt h l v = Some (Stop why,t) ->
    x87 v = x87 s /\ x87 t = x87 s).

Definition procedure_x87 budget helpers code entry :=
  forall s rt hs, List.length (x87 s) + budget <= 8 -> x87_contract helpers rt ->
  forall n pc v, arrives rt hs entry code s n pc v ->
    (exists k, x87_prefix s budget k v) /\
    forall name suffix args, nth_error code pc = Some (Ins name suffix args) ->
      x87_attempt s rt (hs n pc) (Ins name suffix args) v.

Lemma x87_prefix_valid s budget k v :
  List.length (x87 s) + budget <= 8 -> x87_valid (x87 s) ->
  x87_prefix s budget k v -> x87_valid (x87 v).
Proof.
  intros Space [_ Tail] (Bound & words & Length & Words & Stack).
  rewrite Stack. split.
  - rewrite List.length_app. lia.
  - now apply Forall_app.
Qed.

Local Lemma at_zero s budget k v :
  x87_prefix s budget k v -> Nat.eqb k 0 = true -> x87 v = x87 s.
Proof.
  intros (_ & words & Length & _ & Stack) Zero.
  apply Nat.eqb_eq in Zero. rewrite Zero in Length.
  apply length_zero_iff_nil in Length. now rewrite Length in Stack.
Qed.

Local Lemma same_prefix s budget k v t :
  x87_prefix s budget k v -> x87 t = x87 v -> x87_prefix s budget k t.
Proof. unfold x87_prefix. intros Known ->. exact Known. Qed.

(** ## Executing a transfer

    At a checked instruction the stack cannot cause a
    fault. If memory is mapped, a load prefixes the word
    that it reads. A store removes exactly the first word
    of the prefix. *)

Local Lemma ready_at s budget k v write next :
  List.length (x87 s) + budget <= 8 -> x87_prefix s budget k v ->
  x87_change budget k write = Some next -> x87_ready s v write.
Proof.
  intros Space (Bound & words & Length & Values & Stack).
  destruct write; cbn [x87_change x87_ready].
  - destruct words as [|word rest]; cbn [List.length] in Length; subst k; [discriminate|].
    apply Forall_cons_iff in Values as [Top _]. intros _.
    exists word,rest. split; [exact Top|]. split; [exact Stack|].
    unfold x87_room. apply Nat.ltb_lt. rewrite List.length_app. lia.
  - destruct (Nat.ltb k budget) eqn:Room; [|discriminate].
    apply Nat.ltb_lt in Room. intros _. unfold x87_room. apply Nat.ltb_lt.
    rewrite Stack, List.length_app. lia.
Qed.

Local Lemma ready_step rt h s v write a :
  x87_ready s v write ->
  if x87_mapped (effective_address a v) v then
    exists t, audit_step rt h (Extended write a) v = Some (Continue None,t)
  else audit_step rt h (Extended write a) v = None.
Proof.
  intro Ready. cbn [audit_step]. unfold x87_transfer.
  destruct (x87_mapped _ _); [|reflexivity].
  destruct write.
  - destruct Ready as (word & rest & _ & Stack & Room). rewrite Stack, Room.
    eexists. reflexivity.
  - cbn [x87_ready] in Ready. rewrite Ready. eexists. reflexivity.
Qed.

Local Lemma change_prefix s budget k write p v next t :
  x87_prefix s budget k v -> x87_change budget k write = Some next ->
  x87_transfer write p v = Some t -> x87_prefix s budget next t.
Proof.
  intros (Bound & words & Length & Values & Stack). unfold x87_transfer.
  destruct (x87_mapped _ _); [|discriminate].
  destruct write; cbn [x87_change].
  - destruct words as [|word rest]; cbn [List.length] in Length; subst k; [discriminate|].
    rewrite Stack. cbn [app]. destruct (x87_room _); [|discriminate].
    intros Depth Move. injection Depth as <-. injection Move as <-.
    split; [lia|]. exists rest. apply Forall_cons_iff in Values as [_ Tail].
    exact (conj eq_refl (conj Tail eq_refl)).
  - destruct (Nat.ltb k budget) eqn:Room; [|discriminate].
    destruct (x87_room _); [|discriminate]. apply Nat.ltb_lt in Room.
    generalize (read_bytes_range 10 (bytes v) p).
    generalize (read_bytes 10 (bytes v) p). intros word Range Depth Move.
    injection Depth as <-. injection Move as <-. split; [lia|].
    exists (word :: words). split; [cbn [List.length]; now rewrite Length|].
    split; [now constructor|]. cbn [x87 set_x87 app]. now rewrite Stack.
Qed.

(** ## Other instructions

    Integer instructions and changes to the machine stack
    leave the x87 stack alone. At a helper call the checker
    uses the runtime contract. At an exit it requires the
    caller's stack even on a failure path. *)

Local Ltac unchanged_word_stack :=
  let Run := fresh in intro Run; injection Run as <-; reflexivity.

Local Lemma ordinary_stack h i v t :
  step h i v = Next t -> x87 t = x87 v.
Proof.
  destruct i; cbn [step].
  - unchanged_word_stack.
  - destruct (accessible _ _ _); [unchanged_word_stack|discriminate].
  - destruct (size_ltb _ _); [|discriminate].
    destruct (accessible _ _ _); [unchanged_word_stack|discriminate].
  - destruct (accessible _ _ _); [unchanged_word_stack|discriminate].
  - destruct (size_ltb _ _); [unchanged_word_stack|discriminate].
  - destruct (size_ltb _ _); [unchanged_word_stack|discriminate].
  - destruct (binary_writes _); unchanged_word_stack.
  - destruct o; unchanged_word_stack.
  - unchanged_word_stack.
  - destruct z; try discriminate; unchanged_word_stack.
  - destruct z; try discriminate;
      destruct (divide_words _ _ _ _ _); try discriminate; unchanged_word_stack.
  - destruct z; try discriminate; unchanged_word_stack.
  - destruct z; try discriminate; unchanged_word_stack.
  - unchanged_word_stack.
  - destruct (condition_holds _ _); unchanged_word_stack.
  - destruct z; try discriminate; unchanged_word_stack.
  - destruct z; try discriminate; unchanged_word_stack.
  - unchanged_word_stack.
  - destruct (accessible _ _ _); [unchanged_word_stack|discriminate].
Qed.

Local Ltac keep_stack Known Depth Step :=
  injection Depth as <-; injection Step as <- <-; split;
    [eapply same_prefix; [exact Known|reflexivity]|discriminate].

Local Ltac exit_stack Known Depth Step k :=
  let Zero := fresh in destruct (Nat.eqb k 0) eqn:Zero; [|discriminate];
  injection Depth as <-; injection Step as <- <-; split;
    [eapply same_prefix; [exact Known|reflexivity]|
     intros; split; exact (at_zero _ _ _ _ Known Zero)].

Local Lemma depth_step s budget helpers rt h pc k op next v act t :
  x87_contract helpers rt -> x87_prefix s budget k v ->
  x87_depth budget helpers pc k op = Some next ->
  audit_step rt h op v = Some (act,t) ->
  x87_prefix s budget next t /\
  (forall why, act = Stop why -> x87 v = x87 s /\ x87 t = x87 s).
Proof.
  intros Contract Known Depth Step.
  destruct op as [i| | | | | |name|cc target|r a|n a|a r|name r|
                  z n a|z r a|write a|a index dst|a index dst| |a index src|a]; cbn [x87_depth] in Depth; cbn [audit_step] in Step.
  - destruct (step _ _ _) as [u|] eqn:Run; [|discriminate].
    injection Depth as <-. injection Step as <- <-. split; [|discriminate].
    exact (same_prefix _ _ _ _ _ Known (ordinary_stack _ _ _ _ Run)).
  - destruct (accessible _ _ _); [keep_stack Known Depth Step|discriminate].
  - destruct (accessible _ _ _); [keep_stack Known Depth Step|discriminate].
  - destruct (accessible _ _ _); [exit_stack Known Depth Step k|discriminate].
  - exit_stack Known Depth Step k.
  - exit_stack Known Depth Step k.
  - destruct (_ && _) eqn:Approved; [|discriminate]. apply andb_true_iff in Approved as [Member _].
    apply existsb_exists in Member as (callee & Listed & Equal).
    apply String.eqb_eq in Equal. subst callee.
    destruct (call_helper rt name v) as [u|] eqn:Call; [|discriminate].
    injection Depth as <-. injection Step as <- <-. split; [|discriminate].
    exact (same_prefix _ _ _ _ _ Known (Contract _ _ _ Listed Call)).
  - keep_stack Known Depth Step.
  - destruct (accessible _ _ _); [keep_stack Known Depth Step|discriminate].
  - destruct (_ && _); [keep_stack Known Depth Step|discriminate].
  - keep_stack Known Depth Step.
  - destruct (symbol_address rt name); [keep_stack Known Depth Step|discriminate].
  - destruct (_ && _); [keep_stack Known Depth Step|discriminate].
  - destruct (accessible _ _ _); [|discriminate]. unfold cmpxchg_state in Step.
    destruct (Z.eqb _ _); keep_stack Known Depth Step.
  - destruct (x87_transfer _ _ _) as [u|] eqn:Move; [|discriminate].
    injection Step as <- <-. split; [|discriminate].
    exact (change_prefix _ _ _ _ _ _ _ _ Known Depth Move).
  - destruct (accessible _ _ _); [keep_stack Known Depth Step|discriminate].
  - keep_stack Known Depth Step.
  - discriminate.
  - destruct (accessible _ _ _); [keep_stack Known Depth Step|discriminate].
  - destruct (accessible _ _ _); [keep_stack Known Depth Step|discriminate].
Qed.

(** ## Every reachable instruction

    We propagate the prefix from the entry along actual
    machine steps. An arrival alone is enough to get the
    depth and prove readiness, even when execution cannot
    proceed past that instruction. *)

Local Lemma depth_edge s budget helpers rt hs code entry :
  x87_contract helpers rt ->
  transfer_preserves rt hs entry code s (x87_depth budget helpers) (x87_prefix s budget).
Proof.
  intros Contract n pc v pre l op post dst t _ _ _ Known Depth Step.
  exact (proj1 (depth_step _ _ _ _ _ _ _ _ _ _ _ _ Contract Known Depth Step)).
Qed.

Theorem x87_table_sound budget helpers code entry table :
  check_control code entry 0 Nat.eqb (x87_depth budget helpers) table = true ->
  procedure_x87 budget helpers code entry.
Proof.
  intros Checked s rt hs Space Contract n pc v Visit.
  assert (Initial : x87_prefix s budget 0 s).
  { split; [lia|]. exists []. split; [reflexivity|]. split; [constructor|reflexivity]. }
  assert (Equal : forall i j u, x87_prefix s budget i u ->
    Nat.eqb i j = true -> x87_prefix s budget j u).
  { intros i j u Known Eq. apply Nat.eqb_eq in Eq. now subst j. }
  destruct (control_sound rt hs entry code s 0 Nat.eqb (x87_depth budget helpers)
    table (x87_prefix s budget) Checked Initial Equal (depth_edge _ _ _ _ _ _ _ Contract)
    n pc v Visit) as (k & _ & Known & Line).
  split; [now exists k|]. intros name suffix args At.
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line At)
    as (op & next & Decode & Depth & _).
  unfold x87_attempt. rewrite (audit_decode_sound rt (hs n pc) _ _ _ Decode), Decode.
  split.
  - intros write a Match. injection Match as ->.
    pose proof (ready_at _ _ _ _ write _ Space Known Depth) as Ready.
    split; [exact Ready|]. exact (ready_step _ _ _ _ _ _ Ready).
  - split.
    + intros callee Match. injection Match as ->. cbn [x87_depth] in Depth.
      destruct (_ && _) eqn:Approved; [|discriminate].
      apply andb_true_iff in Approved as [_ Zero]. now apply (at_zero _ _ _ _ Known).
    + intros why t Step.
      exact (proj2 (depth_step _ _ _ _ _ _ _ _ _ _ _ _ Contract Known Depth Step) why eq_refl).
Qed.

Theorem audit_x87_sound rounds budget helpers code entry :
  audit_x87 rounds budget helpers code entry = true ->
  procedure_x87 budget helpers code entry.
Proof.
  unfold audit_x87. rewrite andb_true_iff. intros [_ Checked].
  exact (x87_table_sound _ _ _ _ _ Checked).
Qed.

(** ## Returning the caller's stack

    Both runners stop on a return, a stack overflow or
    an access failure. The check covers all three outcomes
    and restores the caller's stack in each case. *)

Theorem x87_run_loop budget helpers code entry s rt hs fuel why t trace :
  procedure_x87 budget helpers code entry ->
  List.length (x87 s) + budget <= 8 -> x87_contract helpers rt ->
  run_loop fuel rt hs entry code s = Some (why,t,trace) ->
  x87 t = x87 s.
Proof.
  intros Checked Space Contract Run.
  destruct (run_loop_last _ _ _ _ _ _ _ _ _ Run)
    as (prefix & pc & v & name & suffix & args & _ & Visit & At & Step).
  destruct (Checked _ _ _ Space Contract _ _ _ Visit) as [_ Every].
  destruct (Every _ _ _ At) as (_ & _ & Exit).
  exact (proj2 (Exit _ _ Step)).
Qed.

Theorem x87_run_procedure budget helpers code entry s rt hs why t trace :
  procedure_x87 budget helpers code entry ->
  List.length (x87 s) + budget <= 8 -> x87_contract helpers rt ->
  unique_labels code = true ->
  run_procedure rt hs entry code s = Some (why,t,trace) ->
  x87 t = x87 s.
Proof.
  intros Checked Space Contract Unique Run.
  exact (x87_run_loop _ _ _ _ _ _ _ _ _ _ _ Checked Space Contract
    (forward_loop _ _ _ _ _ _ _ _ _ Unique (Nat.le_refl _) Run)).
Qed.
