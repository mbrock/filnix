(** Suppose the caller owns two buffers. It passes
    a [[capability]] for the first buffer, but puts the
    address of the second buffer in the pointer. Can
    the function use that address to read either the
    second buffer or its header?

    We answer this question for the ordinary assembly
    audit. A memory operand cannot touch an object whose
    capability the caller withheld. A read-only grant
    protects the same bytes from writes. A trusted runtime
    helper has its own contract for the bytes it preserves. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64NativeHeap Amd64AuditWorld
  Amd64AuditDecode Amd64AuditEffect Amd64AuditCheck Amd64AuditRun.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Which objects can an operand touch?

    We identify an object by its lower bound. If several
    arguments name that object, any one can grant access.
    We include all sixteen header bytes in the region we
    protect, even when the object has no payload. *)

Definition withheld a w b :=
  forall root, In root (root_registers a) -> root_word w root <> b.

Definition excluded a w b need :=
  match need with
  | Read => withheld a w b
  | Write => write_protected a w b
  end.

Definition misses b obj p n :=
  p + n <= b - 16 \/ Z.max b (r_end obj) <= p.

Lemma withheld_protected a w b :
  well_placed a w -> withheld a w b -> write_protected a w b.
Proof.
  intros Layout Closed root Member Own.
  pose proof (entry_roots _ _ Layout _ Member) as Grant.
  specialize (Closed _ Member).
  generalize Closed Own Grant. generalize (root_word w root) (authority w root).
  intros base c Other Equal Input. destruct Input; [discriminate|].
  unfold Amd64Checks.object_cap in Equal. destruct (read_only w base); congruence.
Qed.

Lemma operand_misses a w p n need b obj :
  well_placed a w -> allowed a w p n need ->
  object_region b (m_regions (objects w)) = Some obj ->
  excluded a w b need -> misses b obj p n.
Proof.
  intros Layout Permit Region Closed. unfold misses.
  destruct Permit as [Lo Hi _|Lo Hi _|root reg ReadOnly Member Found Lo Hi|
      root reg al Member Found Lo Hi Pass].
  - pose proof (frames_apart _ _ Layout _ _ Region). lia.
  - pose proof (threads_apart _ _ Layout _ _ Region). lia.
  - subst need.
    pose proof (objects_apart _ _ Layout _ _ _ _ Found Region (Closed _ Member)). lia.
  - assert (Different : root_word w root <> b).
    { destruct need; [exact (Closed _ Member)|].
      intro Same. apply (Closed _ Member). rewrite <- Same.
      exact (payload_grant _ _ _ _ _ _ Layout Member Pass). }
    pose proof (objects_apart _ _ Layout _ _ _ _ Found Region Different). lia.
Qed.

(** ## Before and after each instruction

    An attempted access can fault. We check its address
    before asking whether the machine can take a step.
    If the step succeeds, we also compare the protected
    bytes with the bytes at function entry. *)

Definition protected_bytes a w v :=
  forall b obj, object_region b (m_regions (objects w)) = Some obj ->
  write_protected a w b ->
  forall x, b - 16 <= x < Z.max b (r_end obj) ->
    bytes v x = bytes (initial w) x.

Lemma intact_protected a w v :
  intact a w v -> protected_bytes a w v.
Proof.
  intros [[Mapping Headers] Return Kept] b obj Found Protected x Range.
  destruct (Z_lt_ge_dec x b).
  - apply (Headers _ _ Found). lia.
  - apply (Kept _ _ Found Protected). lia.
Qed.

Definition isolated_operand a w v op :=
  match touches op with
  | Operand addr n need =>
      forall b obj, object_region b (m_regions (objects w)) = Some obj ->
      excluded a w b need -> misses b obj (effective_address addr v) n
  | IndexedRead _ _ | IndexedWrite _ _ => False
  | Registers | Helper _ => True
  end.

Definition isolates a code entry :=
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall n pc v, arrives rt hs entry code (initial w) n pc v ->
    protected_bytes a w v /\
    forall name suffix os, nth_error code pc = Some (Ins name suffix os) ->
    exists op, audit_decode (Ins name suffix os) = Some op /\
      isolated_operand a w v op /\
      forall act t, procedure_step rt (hs n pc) (Ins name suffix os) v = Some (act,t) ->
        protected_bytes a w t.

Theorem procedure_isolation a code entry :
  procedure_safe a code entry -> isolates a code entry.
Proof.
  intros Safe w rt hs Layout Poll n pc v Seen.
  destruct (Safe _ _ _ Layout Poll _ _ _ Seen) as (Intact & Every).
  split; [now apply intact_protected|].
  intros name suffix os At.
  destruct (Every _ _ _ At) as (op & stack & Decode & [_ Permit] & Before & After).
  exists op. split; [exact Decode|]. split.
  - unfold isolated_operand. destruct (touches op) as [|addr width need|fn|addr index|addr index] eqn:Touch;
      try exact I; try exact Permit.
    intros b obj. exact (operand_misses _ _ _ _ _ b obj Layout (proj1 (Before _ _ _ eq_refl))).
  - intros act t Step. exact (intact_protected _ _ _ (proj1 (proj2 (After _ _ Step)))).
Qed.

(** A caller may ask about just one byte. An overlapping
    read counts even when the operand starts in a different
    object and only its last byte reaches this one. *)
Corollary no_excluded_byte a code entry b obj x w rt hs n pc v
    name suffix os op addr width need :
  isolates a code entry -> well_placed a w -> poll_contract a w rt ->
  object_region b (m_regions (objects w)) = Some obj ->
  excluded a w b need -> b - 16 <= x < Z.max b (r_end obj) ->
  nth_error code pc = Some (Ins name suffix os) ->
  audit_decode (Ins name suffix os) = Some op ->
  touches op = Operand addr width need ->
  effective_address addr v <= x < effective_address addr v + width ->
  ~ arrives rt hs entry code (initial w) n pc v.
Proof.
  intros Isolation Layout Poll Found Closed Inside At Decode Touch Overlap Seen.
  destruct (Isolation _ _ _ Layout Poll _ _ _ Seen) as [_ Every].
  destruct (Every _ _ _ At) as (actual & Typed & Protected & _).
  rewrite Decode in Typed. injection Typed as <-.
  unfold isolated_operand in Protected. rewrite Touch in Protected.
  specialize (Protected _ _ Found Closed). unfold misses in Protected. lia.
Qed.
