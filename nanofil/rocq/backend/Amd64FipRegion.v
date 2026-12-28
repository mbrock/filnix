(** The ordinary control table follows both branches of a
    status test. A callee contract can prove that a particular
    test must fall through. We check that the remaining edges
    stay in a chosen set of lines. This lets a client leave
    the exception handler out of a return value proof. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64AuditClaims Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditTable Amd64FipStack Amd64FipCheck
  Amd64FipModel Amd64FipProfiles Amd64FipEndpoint.
Import ListNotations.
Local Open Scope nat_scope.

(** ## Checking a region

    The region includes the entry. At a direct call the
    only possible continuation is the next line. At each
    ordinary instruction we check all successors, except
    where the client proves that only fallthrough is possible. *)

Definition contains_pc (keep : nat -> bool) dst :=
  match dst with Some i => keep i | None => false end.

Definition follows_region ls keep forced pc :=
  match nth_error ls pc with
  | Some (Label (LSym _)) => keep (S pc)
  | Some (Ins name suffix args as l) =>
      match direct_target l with
      | Some _ => keep (S pc)
      | None =>
          if Nat.eqb pc forced then keep (S pc)
          else match audit_decode l with
          | Some op => forallb (fun dst => contains_pc keep (next_pc ls pc dst)) (successors op)
          | None => false
          end
      end
  | _ => false
  end.

Definition region_at ls (tab : list (option knowledge)) keep forced pc :=
  match nth_error tab pc with
  | Some (Some _) => negb (keep pc) || follows_region ls keep forced pc
  | _ => true
  end.

Definition check_region rounds file p keep forced :=
  let ls := body_lines file in
  let tab := profile_table rounds file p in
  contains_pc keep (label_pc ls (profile_name p)) &&
  forallb (region_at ls tab keep forced) (seq 0 (List.length tab)).

Lemma region_step rounds area n file rt link p w keep forced pc v :
  activation rounds area n file rt p w ->
  check_region rounds file p keep forced = true ->
  visiting file rt link n p w pc v -> keep pc = true ->
  follows_region (body_lines file) keep forced pc = true.
Proof.
  intros Active Test Seen Kept.
  destruct (visiting_facts _ _ _ _ _ _ _ _ _ _ Active Seen) as (k & [Row _] & _).
  unfold check_region in Test. cbv zeta in Test.
  rewrite andb_true_iff, forallb_forall in Test. destruct Test as [_ Each].
  assert (Range : (pc < List.length (profile_table rounds file p)))
    by (apply nth_error_Some; congruence).
  specialize (Each pc ltac:(rewrite in_seq; lia)).
  unfold region_at in Each. now rewrite Row, Kept in Each.
Qed.

(** ## Staying in the region

    We need the fallthrough proof only at the designated
    instruction and only for actual visits. The induction
    handles any number of earlier calls or loop iterations. *)

Definition falls_through file rt link n p w pc :=
  forall v name suffix args h dst t,
    visiting file rt link n p w pc v ->
    nth_error (body_lines file) pc = Some (Ins name suffix args) ->
    direct_target (Ins name suffix args) = None ->
    procedure_step rt h (Ins name suffix args) v = Some (Continue dst,t) ->
    dst = None.

Theorem visit_in_region rounds area n file rt link p w keep forced pc v :
  activation rounds area n file rt p w ->
  check_region rounds file p keep forced = true ->
  falls_through file rt link n p w forced ->
  visiting file rt link n p w pc v -> keep pc = true.
Proof.
  intros Active Test Forced Seen.
  induction Seen as [pc Entry|pc v name Seen IH At|
    pc v name suffix args h dst t next Seen IH At Direct Step Next|
    pc v l name target t next Seen IH At Direct Mapped Done Resume].
  - unfold check_region in Test. cbv zeta in Test. apply andb_true_iff in Test as [Here _].
    cbn [image code] in Entry. now rewrite Entry in Here.
  - pose proof (region_step _ _ _ _ _ _ _ _ _ _ _ _ Active Test Seen IH) as Valid.
    unfold follows_region in Valid. cbn [image code] in At. now rewrite At in Valid.
  - pose proof (region_step _ _ _ _ _ _ _ _ _ _ _ _ Active Test Seen IH) as Valid.
    unfold follows_region in Valid. cbn [image code] in At, Next.
    rewrite At, Direct in Valid.
    destruct (pc =? forced) eqn:Here.
    + apply Nat.eqb_eq in Here as ->.
      rewrite (Forced _ _ _ _ _ _ _ Seen At Direct Step) in Next.
      change (Some (S forced) = Some next) in Next. now injection Next as <-.
    + destruct (audit_decode _) as [op|] eqn:Decode; [|discriminate].
      rewrite (audit_decode_sound rt h _ _ _ Decode) in Step.
      apply forallb_forall with (x := dst) in Valid; [|exact (continues_to _ _ _ _ _ _ Step)].
      now rewrite Next in Valid.
  - pose proof (region_step _ _ _ _ _ _ _ _ _ _ _ _ Active Test Seen IH) as Valid.
    rewrite (Resume (matched_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ Active Seen At Direct Done)).
    unfold follows_region in Valid. cbn [image code] in At.
    destruct l as [| |m z args|]; try discriminate.
    now rewrite At, Direct in Valid.
Qed.

(** We can now certify a unique return within the region.
    Other returns may occur in unreachable handlers or in
    other functions of the same assembly file. *)

Definition one_return rounds file p keep forced last :=
  check_region rounds file p keep forced &&
  check_endpoints (body_lines file) (profile_table rounds file p)
    (fun pc k => negb (keep pc) || Nat.eqb pc last).

Theorem returns_here rounds area n file rt link p w keep forced last target t :
  activation rounds area n file rt p w ->
  one_return rounds file p keep forced last = true ->
  falls_through file rt link n p w forced ->
  execution (image file) rt link (S n) (profile_name p) (Amd64AuditWorld.initial w) target t ->
  exists v h, visiting file rt link n p w last v /\
    audit_step rt h Return v = Some (Stop (Returned target),t).
Proof.
  intros Active Check Fall Done. unfold one_return in Check.
  apply andb_true_iff in Check as [Region Test].
  destruct (execution_endpoint _ _ _ _ _ _ _ _ _ _ _ Active Test Done)
    as (pc & k & v & h & Seen & Valid & _ & Return).
  rewrite (visit_in_region _ _ _ _ _ _ _ _ _ _ _ _ Active Region Fall Seen) in Valid.
  cbn [negb orb] in Valid. apply Nat.eqb_eq in Valid as ->. exists v,h. now split.
Qed.
