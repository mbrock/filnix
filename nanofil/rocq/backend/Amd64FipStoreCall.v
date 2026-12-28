(** When a checked setter returns, its caller can read the
    value it stored. We prove this for any checked caller
    that reaches the instruction after the call. The actual
    visit identifies the argument and the earlier push of
    the continuation. We use the callee's return certificate
    to recover the stored word and the permission to read it. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditCheck Amd64AuditAccess Amd64FipStack Amd64FipPush
  Amd64FipFacts Amd64FipCheck Amd64FipModel Amd64FipProfiles Amd64FipPositions
  Amd64FipNested Amd64FipProtection Amd64FipEndpoint Amd64FipStoreExit.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Moving the result to the caller

    The push changes the stack pointer and the scratch
    word below it. The callee sees the caller's RDX in
    the argument register. Its permission comes from
    an original pointer argument of this caller. *)

Lemma inherited_word a b w v address offset value t :
  forwards a b w (child w v address) ->
  posted_word b (child w v address) (setter_address (pushed v address) offset) value t ->
  posted_word a w (setter_address v offset) value t.
Proof.
  intros Pass. change (setter_address (pushed v address) offset) with (setter_address v offset).
  intros (Status & Map & Grant & Word). split; [exact Status|]. split; [exact Map|].
  split; [|exact Word]. exact (forwarded_payload _ _ _ (pushed v address) _ _ _ _ Pass Grant).
Qed.

Lemma posted_read a w x value t :
  well_placed a w -> posted_word a w x value t -> admitted_payload a w x 8 Read 1.
Proof.
  intros Fit (_ & _ & (r & obj & Root & Region & Lo & Hi & Access) & _).
  exists r,obj. split; [exact Root|]. split; [exact Region|]. split; [exact Lo|]. split; [exact Hi|].
  rewrite (payload_grant _ _ _ _ _ _ Fit Root Access) in Access |- *. exact Access.
Qed.

Definition calls_setter rounds file pc callee offset value :=
  call_site (image file) pc = Some (profile_name callee) /\
  select_profile file (profile_name callee) = Some callee /\
  check_store_exit rounds file callee offset value = true.

Lemma setter_invocation rounds area n file rt link p w pc v callee offset value :
  activation rounds area n file rt p w -> visiting file rt link n p w pc v ->
  calls_setter rounds file pc callee offset value ->
  can_call area n file rt p w v (profile_name callee) (link pc) callee.
Proof.
  intros Active Seen [Site [Choice Check]].
  destruct (visiting_facts _ _ _ _ _ _ _ _ _ _ Active Seen) as (k & Row & Facts).
  destruct Active as [Accepted Present Layout Poll].
  unfold call_site in Site. destruct (nth_error _ _) as [l|] eqn:At; [|discriminate].
  destruct (profile_invocation _ _ _ _ _ _ _ _ _ _ _ (link pc) _
    Accepted Present Layout Poll Facts Row At Site) as (body & May & _).
  apply typed_target in Choice.
  rewrite (selected_callee _ _ _ _ _ _ _ _ _ _ May) in Choice. now injection Choice as ->.
Qed.

(** ## The matched continuation

    The caller can be nested and may have made earlier
    calls. We ask only for a visit to the continuation.
    The preceding instruction is a direct call, so the
    control proof recovers a successful execution of
    the named callee in the same file. *)

Theorem setter_continuation rounds area n file rt link p w pc t callee offset value :
  activation rounds area n file rt p w ->
  calls_setter rounds file pc callee offset value ->
  visiting file rt link n p w (S pc) t ->
  exists v, visiting file rt link n p w pc v /\
    accessible S64 (push_at v) v = true /\
    execution (image file) rt link n (profile_name callee) (pushed v (link pc))
      (wrap S64 (link pc)) t /\
    rooted_resumed area (profile_bounds p) w v t /\
    posted_word (profile_bounds p) w (setter_address v offset) value t.
Proof.
  intros Active Setter Seen.
  destruct (profile_called _ _ _ _ _ _ _ _ _ _ _ Active Seen (proj1 Setter))
    as (v & Prior & Mapped & Returned).
  pose proof (setter_invocation _ _ _ _ _ _ _ _ _ _ _ _ _ Active Prior Setter) as May.
  destruct Active as [Checked Present Layout Poll].
  destruct Setter as [Site [Choice Summary]].
  pose proof (nested_space _ _ _ _ _ _ _ _ _ _ May) as Space.
  pose proof (nested_poll _ _ _ _ _ _ _ _ _ _ May) as Valid.
  pose proof (profile_execution_contract _ _ _ _ _ _ Checked w _ _ _ _ _
    (typed_target _ _ _ Choice) Space Valid Returned)
    as Result.
  pose proof (proj2 (profile_resume _ _ _ _ _ _ _ _ _ _ _ _ Layout May Result)) as Resume.
  exists v. split; [exact Prior|]. split; [exact Mapped|]. split; [exact Returned|].
  split; [exact Resume|].
  destruct n as [|n]; [contradiction|].
  assert (Child : activation rounds area n file rt callee (child w v (link pc))).
  { constructor; [exact Checked|exact (proj1 (profile_found _ _ _ Choice))|exact Space|exact Valid]. }
  exact (inherited_word _ _ _ _ _ _ _ _ (passed_roots _ _ _ _ _ _ _ _ _ _ May)
    (proj1 (execution_store_exit _ _ _ _ _ _ _ _ _ _ _ _ Child Choice Summary Returned))).
Qed.

(** A caller that passes on its incoming address unchanged
    can name the written word without knowing any registers
    of the intermediate machine. *)

Definition forwards_rdx rounds file p pc :=
  match nth_error (profile_table rounds file p) pc with
  | Some (Some k) => at_input k RDX 0
  | _ => false
  end.

Theorem posted_at_input rounds area n file rt link p w pc t callee offset value :
  activation rounds area n file rt p w ->
  calls_setter rounds file pc callee offset value -> forwards_rdx rounds file p pc = true ->
  visiting file rt link n p w (S pc) t ->
  posted_word (profile_bounds p) w (setter_address (initial w) offset) value t.
Proof.
  intros Active Setter Address Seen.
  destruct (setter_continuation _ _ _ _ _ _ _ _ _ _ _ _ _ Active Setter Seen)
    as (v & Prior & _ & _ & _ & Result).
  destruct (visiting_facts _ _ _ _ _ _ _ _ _ _ Active Prior)
    as (k & [At _] & [_ [Known _]] & _).
  unfold forwards_rdx in Address. rewrite At in Address.
  unfold setter_address, word_of in *. now rewrite (input_matches _ _ _ _ Known Address) in Result.
Qed.
