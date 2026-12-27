(** We construct a caller for the subtraction procedure.
    The two argument words follow the return address. We
    let the caller choose both integers and keep every
    other part of the layout fixed.

    The thread and stack occupy disjoint intervals. The
    pointer argument is null, so the procedure has no
    writable heap object. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64Labels Amd64LoopAttempt
  Amd64NativeHeap Amd64AuditWorld Amd64AuditCheck Amd64AuditRun
  Amd64AuditBytes Amd64AuditNoWrite Amd64AuditABI Amd64AuditABIRun
  Amd64AuditIncoming Amd64AuditIncomingRun Amd64AuditIncomingExamples.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The incoming words

    We store the two values at addresses 4112 and 4120.
    They sit directly above the word at 4104 that the
    return instruction will pop. *)

Definition difference_bytes x y :=
  let b := write_at S64 (fun _ => 0) 4112 x in
  let b := write_at S64 b 4120 y in
  let b := write_at S64 b 4104 16384 in
  write_at S64 b 6144 2048.

Definition difference_mapping p :=
  ((4032 <=? p) && (p <? 4128)) || ((6144 <=? p) && (p <? 6168)).

Definition difference_machine x y :=
  mkMachine
    (fun r => match r with RSP => 4104 | RBP => 4608 | RDI => 6144 | _ => 0 end)
    (fun _ => false) (difference_bytes x y) difference_mapping.

Definition difference_world x y :=
  World (difference_machine x y)
    (mkMem (fun _ => 0) [] (fun _ => CNone))
    (fun _ => false) (fun _ => CNone).

Definition difference_linkage := mkLinkage (fun _ => None) (fun _ _ => None).

Lemma difference_layout x y : well_placed difference_bounds (difference_world x y).
Proof.
  constructor.
  - change (8 <= 88 <= 4104). lia.
  - vm_compute. discriminate.
  - vm_compute. discriminate.
  - right. vm_compute. discriminate.
  - intros b reg Region. discriminate Region.
  - intros b reg Region. discriminate Region.
  - intros b reg d obj Region. discriminate Region.
  - intros b reg Region. discriminate Region.
  - intros b reg Region. discriminate Region.
  - intros r [<-|[]]. apply EmptyRoot.
Qed.

Lemma difference_placed x y :
  arguments_placed [8;16] difference_bounds (difference_world x y).
Proof.
  pose proof (difference_layout x y) as Layout.
  assert (Closed : no_writable_roots difference_bounds (difference_world x y)).
  { intros root obj _ Own. discriminate Own. }
  constructor; [exact Layout| |].
  - intros base [<-|[<-|[]]]; split; vm_compute; discriminate.
  - intros base Member i Span. apply (no_writable_outside _ _ _ Layout Closed).
    + right. destruct Member as [<-|[<-|[]]]; lia.
    + left. change (4104 + base + i < 6144 + 16).
      destruct Member as [<-|[<-|[]]]; lia.
Qed.

Lemma difference_contract x y :
  argument_contract [8;16] difference_bounds (difference_world x y) difference_linkage.
Proof.
  constructor.
  - intros v t Thread Call. discriminate Call.
  - intros base Member i Span v t Thread Call. discriminate Call.
Qed.

Lemma difference_words x y :
  read_at S64 (difference_bytes x y) 4112 = wrap S64 x /\
  read_at S64 (difference_bytes x y) 4120 = wrap S64 y.
Proof.
  unfold difference_bytes. split; rewrite !read_write_at_apart by (cbn [size_bytes]; lia);
    apply read_write_at_same.
Qed.

Lemma preserved_difference x y s :
  arguments_preserved [8;16] (difference_world x y) s ->
  read_at S64 (bytes s) 4112 = wrap S64 x /\
  read_at S64 (bytes s) 4120 = wrap S64 y.
Proof.
  intro Saved.
  destruct (difference_words x y) as [Left Right]. rewrite <- Left, <- Right.
  split; apply read_at_agree; intros i Span.
  - exact (Saved 8 (or_introl eq_refl) i Span).
  - exact (Saved 16 (or_intror (or_introl eq_refl)) i Span).
Qed.

(** ## Running the emitted instructions

    We fetch the actual line at each position. The machine
    operations remain symbolic so that we can relate the
    two loads to the words the caller supplied. *)

Definition difference_run lk x y hs :=
  run_loop 30 difference_linkage hs difference_symbol
    (emitted_difference lk) (difference_machine x y).

Definition observed_difference (result : procedure_result) :=
  match result with
  | Some (Returned target,t,_) => Some (target,get_reg S64 RDX t)
  | _ => None
  end.

Local Definition after_lines lk x y hs fuel tick pc s :=
  arrives difference_linkage hs difference_symbol (emitted_difference lk) (difference_machine x y)
    tick pc s ->
  observed_difference (run_at fuel difference_linkage hs (emitted_difference lk) tick pc s) =
    Some (16384,wrap S64 (x-y)).

Local Lemma next_line lk x y hs fuel tick pc s l t :
  nth_error (emitted_difference lk) pc = Some l ->
  procedure_step difference_linkage (hs tick pc) l s = Some (Continue None,t) ->
  after_lines lk x y hs fuel (next_tick tick l) (S pc) t ->
  after_lines lk x y hs (S fuel) tick pc s.
Proof.
  intros At Step Later Seen.
  assert (There : arrives difference_linkage hs difference_symbol (emitted_difference lk)
    (difference_machine x y) (next_tick tick l) (S pc) t).
  { destruct l as [[|name]|fixed|op suffix args|dir]; try discriminate Step.
    - injection Step as <-. exact (ArriveLabel _ _ _ _ _ _ _ _ _ Seen At).
    - eapply ArriveNext; [exact Seen|exact At|exact Step|reflexivity]. }
  specialize (Later There). cbn [run_at].
  rewrite At, Step. cbn [next_pc resume_pc].
  destruct (run_at _ _ _ _ _ _ _) as [[[why u] tr]|]; destruct l; exact Later.
Qed.

(** Both entry paths return within the first twenty-five
    lines. We evaluate that prefix once and reuse it for
    every instruction fetch in the proof. *)

Local Lemma prefix_line (code : list line) n pc l :
  nth_error (firstn n code) pc = Some l -> nth_error code pc = Some l.
Proof.
  revert code pc. induction n as [|n IH]; intros [|head code] [|pc]; try discriminate.
  - exact (fun H => H).
  - exact (IH code pc).
Qed.

Local Ltac compute_prefix :=
  match goal with
  | |- after_lines ?lk _ _ _ _ _ _ _ =>
      let prefix := eval vm_compute in (firstn 25 (emitted_difference lk)) in
      let code := fresh "Code" in
      assert (code : firstn 25 (emitted_difference lk) = prefix) by (vm_compute; reflexivity)
  end.

Local Ltac next_emitted :=
  match goal with
  | Code : firstn ?n (emitted_difference ?lk) = ?prefix
    |- after_lines ?lk ?x ?y ?hs (S ?fuel) ?tick ?pc ?s =>
      let line := eval cbn [nth_error] in (nth_error prefix pc) in
      let Here := fresh "Here" in
      assert (Here : nth_error (emitted_difference lk) pc = line)
        by (apply (prefix_line _ n); rewrite Code; reflexivity);
      eapply (next_line _ _ _ _ _ _ _ _ _ _ Here); clear Here;
      [reflexivity|cbn [next_tick]];
      match goal with
      | |- after_lines _ _ _ _ _ _ _ ?state =>
          let m := fresh "m" in set (m := state)
      end
  end.

Local Lemma argument_words lk x y hs tick pc s :
  lk = "export" \/ lk = "local" ->
  arrives difference_linkage hs difference_symbol (emitted_difference lk)
    (difference_machine x y) tick pc s ->
  read_at S64 (bytes s) 4112 = wrap S64 x /\
  read_at S64 (bytes s) 4120 = wrap S64 y.
Proof.
  intros Linkage Seen.
  apply preserved_difference.
  exact (argument_values _ _ _ _ _ _ _ _ _ _ (difference_checked _ Linkage)
    (difference_placed x y) (difference_contract _ _) Seen).
Qed.

Local Lemma enter_difference lk x y hs pc :
  unique_labels (emitted_difference lk) = true ->
  label_pc (emitted_difference lk) difference_symbol = Some pc ->
  after_lines lk x y hs 30 0 pc (difference_machine x y) ->
  observed_difference (difference_run lk x y hs) = Some (16384,wrap S64 (x-y)).
Proof.
  intros Names Entry Later. unfold difference_run, run_loop. rewrite Names, Entry.
  exact (Later (ArriveEntry _ _ _ _ _ _ Entry)).
Qed.

Local Lemma return_difference lk x y hs fuel tick pc s :
  nth_error (emitted_difference lk) pc = Some (ins0 "ret" []) ->
  accessible S64 (get_reg S64 RSP s) s = true ->
  read_at S64 (bytes s) (get_reg S64 RSP s) = 16384 ->
  (arrives difference_linkage hs difference_symbol (emitted_difference lk)
    (difference_machine x y) tick pc s -> get_reg S64 RDX s = wrap S64 (x-y)) ->
  after_lines lk x y hs (S fuel) tick pc s.
Proof.
  intros At Map Target Value Seen.
  cbn [run_at]. rewrite At. cbn [ins0 procedure_step]. rewrite Map, Target.
  cbn [observed_difference]. rewrite get_set_reg_other by discriminate.
  now rewrite (Value Seen).
Qed.

Local Ltac register_values :=
  repeat match goal with
  | |- context [get_reg ?z ?r (set_bytes ?b ?s)] =>
      rewrite (get_reg_set_bytes b z r s)
  | |- context [get_reg ?z ?r (set_flags ?h ?e ?s)] =>
      rewrite (get_reg_set_flags h e z r s)
  | |- context [get_reg ?z ?r (set_reg ?width ?dst ?v ?s)] =>
      first [constr_eq r dst; rewrite (get_set_reg_same z width r v s) by reflexivity
            |rewrite (get_set_reg_other z width dst r v s) by discriminate]
  | |- context [get_reg ?z ?r ?m] =>
      is_var m;
      let body := eval unfold m in m in
      change (get_reg z r m) with (get_reg z r body);
      cbn [binary_writes binary_value source_value]
  end.

Local Ltac read_word_at addr value word :=
  match goal with
  | |- context [read_at S64 (bytes ?s) (effective_address ?a ?s)] =>
      let At := fresh "At" in
      assert (At : effective_address a s = addr) by reflexivity;
      change (read_at S64 (bytes s) addr = wrap S64 value) in word;
      rewrite At,word
  end.

Lemma run_export x y hs :
  observed_difference (difference_run "export" x y hs) = Some (16384,wrap S64 (x-y)).
Proof.
  apply (enter_difference _ _ _ _ 5); [vm_compute; reflexivity|vm_compute; reflexivity|].
  compute_prefix. do 17 next_emitted.
  apply return_difference; [|reflexivity|reflexivity|].
  { apply (prefix_line _ 25). rewrite Code. reflexivity. }
  intro Seen.
  destruct (argument_words _ _ _ _ _ _ _ (or_introl eq_refl) Seen) as [Left Right].
  register_values.
  read_word_at 4112 x Left.
  read_word_at 4120 y Right.
  now rewrite !wrap_wrap, wrap_sub_l, wrap_sub_r.
Qed.

Lemma run_local x y hs :
  observed_difference (difference_run "local" x y hs) = Some (16384,wrap S64 (x-y)).
Proof.
  apply (enter_difference _ _ _ _ 4); [vm_compute; reflexivity|vm_compute; reflexivity|].
  compute_prefix. do 20 next_emitted.
  apply return_difference; [|reflexivity|reflexivity|].
  { apply (prefix_line _ 25). rewrite Code. reflexivity. }
  intro Seen. destruct (difference_words x y) as [Left Right].
  register_values.
  read_word_at 4112 x Left.
  read_word_at 4120 y Right.
  now rewrite !wrap_wrap, wrap_sub_l, wrap_sub_r.
Qed.

(** ## The result for arbitrary inputs

    The result register holds the difference modulo the
    machine word size. The caller also receives its saved
    registers, its return address and both stack words
    unchanged. *)

Local Opaque run_loop emitted_difference.

Theorem difference_returns lk x y hs :
  lk = "export" \/ lk = "local" ->
  exists t trace,
    difference_run lk x y hs = Some (Returned 16384,t,trace) /\
    get_reg S64 RDX t = wrap S64 (x-y) /\
    restored difference_bounds (difference_world x y) 16384 t /\
    arguments_preserved [8;16] (difference_world x y) t /\
    read_at S64 (bytes t) 4112 = wrap S64 x /\
    read_at S64 (bytes t) 4120 = wrap S64 y.
Proof.
  intro Linkage.
  assert (Result : observed_difference (difference_run lk x y hs) = Some (16384,wrap S64 (x-y))).
  { destruct Linkage as [->| ->]; [apply run_export|apply run_local]. }
  destruct (difference_run lk x y hs) as [[[why t] trace]|] eqn:Run; [|discriminate].
  destruct why; try discriminate. injection Result as -> Value.
  exists t,trace. split; [reflexivity|]. split; [exact Value|].
  unfold difference_run in Run.
  destruct (arguments_exit _ _ _ _ _ _ _ _ _ _ _ (difference_checked _ Linkage)
    (difference_placed x y) (difference_contract _ _) Run) as [Exit Saved].
  split; [exact Exit|]. split; [exact Saved|].
  exact (preserved_difference _ _ _ Saved).
Qed.
