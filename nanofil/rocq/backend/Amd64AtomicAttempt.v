(** An atomic pointer operation passes the checked address
    and [[lower]] word to a helper. We recover both words when
    the machine arrives at the call instruction. The helper can
    fail to return a result.

    The stack and register emitters prepare the arguments with
    different instruction sequences. We use the same proof to
    trace both words through either sequence. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64LoopGuard Amd64LoopOperand Amd64LoopAttempt
  Amd64NativeCompilation Amd64NativeOperand Amd64Atomic Amd64PointerCas.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Arguments for each operation

    A load passes the checked pair first. A store and a [[cas]]
    pass the thread first, so the pair occupies the second and
    third argument registers. *)

Record atomic_setup := mkAtomicSetup {
  load_moves : list line;
  store_moves : value -> list line;
  exchange_moves : value -> value -> list line
}.

Inductive atomic_call (moves : atomic_setup) : access -> list line -> string -> gpr -> gpr -> Prop :=
| AtomicLoadAt d off p :
    atomic_call moves (ALoadPointer d off [AtomicRead] p)
      (load_moves moves) atomic_load_symbol RDI RSI
| AtomicStoreAt off v p :
    atomic_call moves (AStorePointer off v (AtValue p) [AtomicWrite])
      (store_moves moves v) atomic_store_symbol RSI RDX
| AtomicExchangeAt d off p e v :
    atomic_call moves (ACas d P CasP off p e v)
      (exchange_moves moves e v) cas_symbol RSI RDX.

Definition call_layout moves ac body :=
  forall setup name addr lower,
    atomic_call moves ac setup name addr lower ->
    exists rest, body = setup ++ ins0 "call" [plt name] :: rest /\
      address_path RAX setup addr /\ address_path RCX setup lower.

(** ## Following the arguments back to the check

    The two moves that save the destination pointer run in the
    same execution. We follow both words back at once to recover
    one common machine state at the entrance. *)
Lemma arrival_pair rt hs entry code s r moves last pc n v :
  address_path r moves last ->
  placed_at code pc moves ->
  arrives rt hs entry code s n (pc + List.length moves) v ->
  forall q other, address_path q moves other ->
  exists k u, n = k + List.length moves /\ arrives rt hs entry code s k pc u /\
    get_reg S64 last v = get_reg S64 r u /\ get_reg S64 other v = get_reg S64 q u.
Proof.
  intro Path. revert pc.
  induction Path as [r|r mid last op suffix args moves Step Tail IH];
    intros pc Here Seen q other Second.
  - inversion Second; subst. rewrite Nat.add_0_r in Seen.
    exists n,v. rewrite Nat.add_0_r. auto.
  - inversion Second as [|r' mid' last' op' suffix' args' moves' Step' Tail']; subst.
    destruct (placed_tail _ _ _ _ Here) as [Line Suffix].
    cbn [List.length] in Seen. rewrite Nat.add_succ_r, <- Nat.add_succ_l in Seen.
    destruct (IH _ Suffix Seen _ _ Tail') as (k & w & Count & At & First & Next).
    destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ At Line)
      as (j & u & -> & Prior & Go).
    exists j,u. split; [cbn; lia|]. split; [exact Prior|].
    rewrite First, Next. exact (conj (Step _ _ _ _ Go) (Step' _ _ _ _ Go)).
Qed.

(** We use an arrival before the call. If the helper returns,
    the step records precisely its result. The argument facts
    also hold if the call faults. *)
Definition tested_calls rt hs entry code s first side x need moves ac :=
  forall setup name addr lower n call,
    let count := List.length setup in
    let pos := first + count in
    atomic_call moves ac setup name addr lower ->
    arrives rt hs entry code s n pos call ->
    count <= n /\
    nth_error code pos = Some (ins0 "call" [plt name]) /\
    procedure_step rt (hs n pos) (ins0 "call" [plt name]) call =
      option_map (fun t => (Continue None,t)) (call_helper rt name call) /\
    exists u, arrives rt hs entry code s (n-count) first u /\
      operand_tests u side x need /\
      get_reg S64 addr call = get_reg S64 RAX u /\
      get_reg S64 lower call = get_reg S64 RCX u.

Lemma placed_setup code first setup l rest :
  placed_at code first (setup ++ l :: rest) ->
  placed_at code first setup /\ nth_error code (first + List.length setup) = Some l.
Proof.
  intro Body. split.
  - intros i m Line. apply Body. rewrite nth_error_app1; [exact Line|].
    apply nth_error_Some. now rewrite Line.
  - apply Body. rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

Theorem checked_calls rt hs entry code s first side x need moves ac body :
  call_layout moves ac body ->
  placed_at code first body ->
  tested_entry rt hs entry code s first side x need ->
  tested_calls rt hs entry code s first side x need moves ac.
Proof.
  intros Layout Body Entry setup name addr lower n call count pos Site Seen.
  destruct (Layout _ _ _ _ Site) as (rest & Lines & Address & Lower).
  rewrite Lines in Body.
  destruct (placed_setup _ _ _ _ _ Body) as [Here Line].
  destruct (arrival_pair _ _ _ _ _ _ _ _ _ _ _ Address Here Seen _ _ Lower)
    as (k & u & N & Start & A & B).
  fold count in N. split; [lia|]. split; [exact Line|]. split.
  - apply procedure_helper. destruct Site; discriminate.
  - exists u. replace (n-count) with k by lia.
    exact (conj Start (conj (Entry _ _ Start) (conj A B))).
Qed.
