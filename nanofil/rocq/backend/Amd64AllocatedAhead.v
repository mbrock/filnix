(** The register emitter tests the entire span of a scheduled
    [[check_ahead|check]]. The IR can defer a [[trap]] on the
    extra bytes. We compare these outcomes both when the allocator
    keeps the access separate and when it folds in the preceding
    pointer addition. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Plan Layout Regs Amd64Access Amd64Flow Amd64IR
  Amd64Pair Amd64ReusedCheck Amd64AllocatedPair Amd64FlightAdd Amd64FlightPair.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## A separate check and access pair

    Preparation replaces the scheduled check with a full check.
    From that point the selector and register emitter see the
    same input as for an ordinary pair. *)

Definition prepared_allocated_pair rt hs rc b i s first raw rest single proofs :=
  match Fuse.prepared_insts (first :: raw :: rest) with
  | check :: access :: tail =>
      emitted_allocated_pair rt hs rc b i s check access tail single proofs
  | _ => None
  end.

Theorem allocated_scheduled_pair ge cfg b rest j e m p q n rights al own raw rt hs rc i s
    a c out m' post :
  lookup p e = Some (WPtr (mkPtr a c)) -> raw_address a 0 = a ->
  0 < own < n -> Validate.raw_access raw <> None ->
  allocated_pair_agrees ge cfg b rest j e m (aligned_test p q q None n rights al) raw rt hs rc i s
    (access_res m a c n rights al) (failure_label_aligned (rc_cx rc) n rights al) out m' post ->
  forall single proofs,
    scheduled_agreement ge cfg b rest j e m p q n rights al own raw a c
      (prepared_allocated_pair rt hs rc b i s
        (scheduled_test p q n rights al own) raw rest single proofs)
      s (failure_label_aligned (rc_cx rc) n rights al) out m' post.
Proof.
  intros P W N Raw Pair single proofs.
  unfold prepared_allocated_pair. rewrite prepared_schedule by exact Raw.
  apply schedule_agree; [exact P|exact W|exact N|]. exact (Pair single proofs).
Qed.

(** ## Adding the offset before the check

    The IR binds the computed address before the scheduled
    check. The allocator can keep that address in the accumulator
    throughout the check and the raw access. *)

Definition prepared_flight rt hs rc b reads i s flight test raw rest single before after :=
  match Fuse.prepared_insts (flight :: test :: raw :: rest) with
  | add :: check :: access :: tail =>
      match select_flight reads i single before after add check access tail with
      | Some ei => run_flow rt hs (reinst_lines rc b ei) s
      | None => None
      end
  | _ => None
  end.

Theorem flight_scheduled_pair ge cfg b rest j e m p d delta q n rights al own raw
    rt hs rc reads i s a c out m' post :
  let addr := raw_address a delta in
  let flight := flight_add p d delta in
  let test := scheduled_test d q n rights al own in
  let e1 := put d (WPtr (mkPtr addr c)) e in
  lookup p e = Some (WPtr (mkPtr a c)) ->
  0 < own < n -> Validate.raw_access raw <> None ->
  flight_agrees ge cfg b rest j e m flight (flight_test d q n rights al) raw rt hs rc reads i s
    (access_res m addr c n rights al) (failure_label_aligned (rc_cx rc) n rights al) out m' post ->
  step ge (at_code cfg b (flight :: test :: raw :: rest) j e m) =
    Next (at_code cfg b (test :: raw :: rest) j e1 m) /\
  forall single before after,
    scheduled_agreement ge cfg b rest j e1 m d q n rights al own raw addr c
      (prepared_flight rt hs rc b reads i s flight test raw rest single before after)
      s (failure_label_aligned (rc_cx rc) n rights al) out m' post.
Proof.
  intros addr flight test e1 P N Raw Pair. split; [now apply flight_add_step|].
  intros single before after.
  specialize (Pair single before after). unfold three_steps, flight in Pair.
  rewrite (flight_add_step _ _ _ _ _ _ _ _ _ _ _ _ P) in Pair.
  assert (Kept : Fuse.prepared_insts (flight :: test :: raw :: rest) =
                  flight :: aligned_test d q d None n rights al :: raw :: Fuse.prepared_insts rest).
  { change (flight :: Fuse.prepared_insts (test :: raw :: rest) =
            flight :: aligned_test d q d None n rights al :: raw :: Fuse.prepared_insts rest).
    unfold test. now rewrite prepared_schedule. }
  unfold prepared_flight. rewrite Kept.
  apply schedule_agree; [|apply flight_add_exact|exact N|exact Pair].
  unfold e1. rewrite lookup_put_name. unfold name_eqb. now rewrite term_eqb_refl.
Qed.
