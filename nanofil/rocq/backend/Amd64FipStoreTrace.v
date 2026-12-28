(** We connect the setter's store to the caller's load.
    The witness identifies the call, the nested visit to
    the store and the state that resumes the caller. The
    store and the load use the same address. We recover
    both permissions from the caller's pointer argument. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Abi Layout Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditCheck Amd64AuditWorld Amd64AuditAccess Amd64AuditInterface
  Amd64AuditSafety Amd64FipStack Amd64FipPush Amd64FipFacts Amd64FipCheck
  Amd64FipModel Amd64FipProfiles Amd64FipPositions Amd64FipNested
  Amd64FipEndpoint Amd64FipStoreExit Amd64FipStoreCall Amd64FipStoreRead Amd64FipStoreResult.
Import ListNotations.
Local Open Scope nat_scope.

(** ## The earlier store

    A continuation visit gives us the state at the call
    and the returned machine. We inspect the execution
    that connected them. This supplies a nested visit to
    the exact store that established the returned value. *)

Definition store_chain area file rt link n p w pc callee offset value :=
  let x := setter_address (initial w) offset in
  exists u i s t wide,
    visiting file rt link n p w pc u /\
    accessible S64 (push_at u) u = true /\
    execution (image file) rt link n (profile_name callee) (pushed u (link pc))
      (wrap S64 (link pc)) t /\
    reached (image file) rt link (S n) (profile_name p) (initial w)
      (profile_name callee) (pushed u (link pc)) i s /\
    local_opcode (body_lines file) i = Some (put_word wide value) /\
    (wide = true -> get_reg S64 RDX s = wrap S64 value) /\
    get_reg S64 RAX s = x /\
    bytes t = write_at S64 (bytes s) x (stored_bits wide value) /\
    visiting file rt link n p w (S pc) t /\
    rooted_resumed area (profile_bounds p) w u t /\
    posted_word (profile_bounds p) w x value t.

Lemma setter_store rounds area n file rt link p w pc t callee offset value :
  activation rounds area n file rt p w ->
  calls_setter rounds file pc callee offset value -> forwards_rdx rounds file p pc = true ->
  visiting file rt link n p w (S pc) t ->
  store_chain area file rt link n p w pc callee offset value.
Proof.
  intros Active Setter Forward Seen.
  destruct (setter_continuation _ _ _ _ _ _ _ _ _ _ _ _ _ Active Setter Seen)
    as (u & Prior & Mapped & Returned & Resume & Posted).
  destruct (visiting_facts _ _ _ _ _ _ _ _ _ _ Active Prior)
    as (k & [At _] & [_ [Known _]] & _).
  unfold forwards_rdx in Forward. rewrite At in Forward.
  assert (Address : setter_address u offset = setter_address (initial w) offset).
  { unfold setter_address, word_of. now rewrite (input_matches _ _ _ _ Known Forward). }
  pose proof (setter_invocation _ _ _ _ _ _ _ _ _ _ _ _ _ Active Prior Setter) as May.
  destruct Setter as (Site & Choice & Summary).
  destruct n as [|n]; [contradiction|].
  assert (Child : activation rounds area n file rt callee (child w u (link pc))).
  { constructor; [exact (active_file _ _ _ _ _ _ _ Active)|exact (proj1 (profile_found _ _ _ Choice))
      |exact (nested_space _ _ _ _ _ _ _ _ _ _ May)|exact (nested_poll _ _ _ _ _ _ _ _ _ _ May)]. }
  destruct (execution_store_exit _ _ _ _ _ _ _ _ _ _ _ _ Child Choice Summary Returned)
    as (_ & i & s & wide & Written & Line & Ready & AtWord & Effect).
  change (setter_address (initial (child w u (link pc))) offset) with (setter_address u offset)
    in AtWord, Effect.
  rewrite Address in AtWord, Effect, Posted.
  exists u,i,s,t,wide. split; [exact Prior|]. split; [exact Mapped|]. split; [exact Returned|].
  split.
  - unfold call_site in Site. destruct (nth_error _ _) as [l|] eqn:Here; [|discriminate].
    eapply InCallee; [exact Prior|exact Here|exact Site|exact Mapped|].
    exact (AtLevel _ _ _ _ _ _ _ _ Written).
  - split; [exact Line|]. split; [exact Ready|].
    exact (conj AtWord (conj Effect (conj Seen (conj Resume Posted)))).
Qed.

(** ## The complete result

    Every completed execution returns the literal that
    the callee stored. We also name the original argument
    that authorized the write and the later read. The
    function may fault or diverge before returning. *)

Definition paired_result sy f area file rt link n p w pc count callee offset value dst target t :=
  let x := setter_address (initial w) offset in
  profile_result area p w target t /\
  get_reg S64 RDX t = wrap S64 value /\
  granted_by_argument sy f (profile_bounds p) w x 8 Write 1 /\
  granted_by_argument sy f (profile_bounds p) w x 8 Read 1 /\
  store_chain area file rt link n p w pc callee offset value /\
  exists u, visiting file rt link n p w (S pc + count) u /\
    read_at S64 (bytes u) x = wrap S64 value /\
    loaded_from rt (body_lines file) (S pc + count) u dst x value.

Theorem paired_execution sy f rounds area n file rt link p w keep pc count tail
    callee offset value dst target t :
  function_interface sy f = Some (inputs p) ->
  activation rounds area n file rt p w -> select_profile file (profile_name p) = Some p ->
  calls_setter rounds file pc callee offset value ->
  returns_word rounds file p keep pc count tail offset dst = true ->
  execution (image file) rt link (S n) (profile_name p) (initial w) target t ->
  paired_result sy f area file rt link n p w pc count callee offset value dst target t.
Proof.
  intros Spec Active Selected Setter Check Done.
  destruct (setter_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Active Setter Check Done)
    as (Exact & Read & u & Load & Word & Event).
  unfold returns_word in Check. cbv zeta in Check. unfold reads_setter in Check.
  rewrite !andb_true_iff in Check. destruct Check as [[[[_ [[Forward Quiet] _]] _] _] _].
  destruct (no_writes_sound _ _ _ _ _ _ _ _ _ _ _ Active Quiet Load) as (v & Prior & _).
  pose proof (setter_store _ _ _ _ _ _ _ _ _ _ _ _ _ Active Setter Forward Prior) as Chain.
  split.
  - destruct Active as [Accepted _ Layout Poll].
    exact (profile_execution _ _ _ _ _ _ _ _ _ _ Accepted Selected Layout Poll Done).
  - split; [exact Exact|]. split.
    + destruct (posted_at_input _ _ _ _ _ _ _ _ _ _ _ _ _ Active Setter Forward Prior)
        as (_ & _ & WriteOk & _).
      exact (argument_permission _ _ _ _ _ _ _ _ Spec WriteOk).
    + split; [exact (argument_permission _ _ _ _ _ _ _ _ Spec Read)|].
      split; [exact Chain|]. exists u. exact (conj Load (conj Word Event)).
Qed.
