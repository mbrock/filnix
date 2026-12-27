(** We connect the pointer returned by an earlier lookup
    to a second [[check]]. The lower word must name an
    object or be zero. The primary word needs no such
    restriction. The instructions of the second check
    decide whether the pair permits the next access. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64Access
  Amd64Guarded Amd64NativePolicy Amd64NativeHeap Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditWorld Amd64AuditPointerSpill Amd64AuditShadowRoots.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The words being checked

    Each arrival at the second check refers to an
    earlier visit to the primary read. We keep the
    original machine state so we can identify the
    address bytes and the corresponding shadow slot. *)

Definition loaded_pair rt hs entry code a w storage source n t :=
  exists k v, k < n /\ arrives rt hs entry code (initial w) k source v /\
    fetched_lower a w storage v /\ transferred_pointer v t.

Definition loaded_at rt hs entry code a w storage source pc :=
  forall n t, arrives rt hs entry code (initial w) n pc t ->
    loaded_pair rt hs entry code a w storage source n t.

Lemma loaded_root rt hs entry code a w storage source n t :
  loaded_pair rt hs entry code a w storage source n t ->
  exists c, native_root (objects w) (read_only w) (get_reg S64 RCX t) c.
Proof.
  intros (k & v & _ & _ & (_ & c & _ & _ & _ & Root) & _ & _ & Lower).
  exists c. now rewrite Lower.
Qed.

Lemma loaded_input rt hs entry code a w storage source n t :
  well_placed a w -> intact a w t ->
  loaded_pair rt hs entry code a w storage source n t ->
  exists c, native_root (objects w) (read_only w) (get_reg S64 RCX t) c /\
    guard_input t (objects w) (get_reg S64 RCX t) c.
Proof.
  intros Layout Stable Pair.
  destruct (loaded_root _ _ _ _ _ _ _ _ _ _ Pair) as (c & Root).
  exists c. split; [exact Root|].
  exact (headers_at_operand _ _ t t _ _ (intact_headers _ _ _ Layout Stable)
           Root eq_refl eq_refl eq_refl).
Qed.

Lemma loaded_kept rt hs entry code a w storage source n m t u :
  loaded_pair rt hs entry code a w storage source n t ->
  n <= m -> check_keeps t u ->
  loaded_pair rt hs entry code a w storage source m u.
Proof.
  intros (k & v & Earlier & Seen & Fetched & Readable & Address & Lower) Later (_ & _ & Kept).
  exists k,v. split; [lia|]. split; [exact Seen|]. split; [exact Fetched|].
  split; [exact Readable|]. unfold get_reg. rewrite !Kept by discriminate. now split.
Qed.

(** The decision includes the rejecting branch.
    A null lower word, for instance, stops the
    lookup before the header read. *)

Theorem loaded_decision rt hs entry code a w storage source pc n t cx width need al :
  well_placed a w -> intact a w t ->
  loaded_at rt hs entry code a w storage source pc ->
  arrives rt hs entry code (initial w) n pc t ->
  supported_check width al ->
  exists c pass,
    native_root (objects w) (read_only w) (get_reg S64 RCX t) c /\
    access_decision (access_res (objects w) (get_reg S64 RAX t) c width need al) =
      Some pass /\
    decides (guard_lines cx None width need al) t
      (failure_label_aligned cx width need al) pass.
Proof.
  intros Layout Stable Loaded Seen Supported.
  destruct (loaded_input _ _ _ _ _ _ _ _ _ _ Layout Stable (Loaded _ _ Seen))
    as (c & Root & Input).
  destruct (guard_decides cx t _ _ _ _ None _ need _ Supported Input eq_refl eq_refl I)
    as (pass & Answer & Decision).
  exists c,pass. exact (conj Root (conj Answer Decision)).
Qed.

(** ## Arrivals inside the check

    The null and lower-bound tests come before
    the first read of the header. Reaching that read
    proves that these two tests passed. Reaching the
    payload additionally proves the upper bound. *)

Definition base_tests target :=
  [ins "test" "q" [reg "rcx";reg "rcx"]; ins0 "jz" [sym target];
   ins "cmp" "q" [reg "rcx";reg "rax"]; ins0 "jb" [sym target]].

Lemma base_arrival rt hs entry code s pc target n t :
  placed_at code pc (base_tests target) ->
  arrives rt hs entry code s n (pc+4) t ->
  exists k v, n = k+4 /\ arrives rt hs entry code s k pc v /\
    check_keeps v t /\ native_base t.
Proof.
  intros Here Seen.
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Here
              ltac:(repeat constructor) ltac:(repeat constructor) Seen)
    as (k & v & Earlier & At & Flow).
  unfold base_tests in Flow.
  destruct (base_decides v target (flags_from hs k pc)) as (u & Check & Kept).
  destruct (negb (get_reg S64 RCX v =? 0)%Z &&
    (get_reg S64 RCX v <=? get_reg S64 RAX v)%Z) eqn:Passed.
  - rewrite (checked_flow rt _ _ _ _ Check) in Flow. injection Flow as <-.
    exists k,v. split; [exact Earlier|]. split; [exact At|]. split; [exact Kept|].
    rewrite andb_true_iff, negb_true_iff, Z.eqb_neq, Z.leb_le in Passed.
    destruct Kept as (_ & _ & Regs).
    unfold native_base, get_reg. now rewrite !Regs by discriminate.
  - rewrite (checked_exit rt _ _ _ _ _ Check eq_refl) in Flow. discriminate.
Qed.

Lemma loaded_header rt hs entry code a w storage source pc target n t :
  loaded_at rt hs entry code a w storage source pc ->
  placed_at code pc (base_tests target) ->
  arrives rt hs entry code (initial w) n (pc+4) t ->
  loaded_pair rt hs entry code a w storage source n t /\ native_base t.
Proof.
  intros Loaded Here Seen.
  destruct (base_arrival _ _ _ _ _ _ _ _ _ Here Seen) as (k & u & Earlier & Start & Kept & Base).
  split; [|exact Base].
  exact (loaded_kept _ _ _ _ _ _ _ _ k n _ _ (Loaded _ _ Start) ltac:(lia) Kept).
Qed.

Lemma loaded_payload rt hs entry code a w storage source pc cx width need al n t :
  let lines := guard_lines cx None width need al in
  loaded_at rt hs entry code a w storage source pc -> supported_check width al ->
  placed_at code pc lines ->
  arrives rt hs entry code (initial w) n (pc + List.length lines) t ->
  loaded_pair rt hs entry code a w storage source n t /\ native_policy t None width need al.
Proof.
  intros lines Loaded Supported Here Seen.
  destruct (arrival_guard _ _ _ _ _ _ _ _ _ _ _ _ _ Here Seen)
    as (Count & u & Start & Flow).
  destruct (native_guard_passed _ _ _ _ _ _ _ _ _ _ Supported Flow)
    as (_ & Kept & _ & Policy).
  split; [|exact Policy].
  eapply loaded_kept; [exact (Loaded _ _ Start)| |exact Kept].
  unfold guard_start. lia.
Qed.
