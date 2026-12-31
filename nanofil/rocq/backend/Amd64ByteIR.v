(** We run the two-block IR function on an arbitrary pointer
    and memory. It checks a word for writing, stores a literal
    and then reads one unsigned byte. We give the result in
    terms of the same low bits and byte order as the machine
    so that we can compare the two executions. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Coverage.
From Backend Require Import Amd64Word Amd64Memory Amd64ByteFamily.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The observable result

    We build the frame with the ordinary calling convention
    and give the interpreter fuel to enter both blocks.
    The frame has no local objects. We observe memory in the
    configuration that takes the final return or trap step. *)

Definition byte_env n d := mkGenv (byte_ir n d) [] InterpRuntime.free.

Definition byte_run n d m p m' o :=
  exists fr t,
    call_frame (byte_function n d) [WPtr p] = Some fr /\
    reachable (byte_env n d) (mkConfig fr [] m 2) t /\
    c_mem t = m' /\ Semantics.step (byte_env n d) t = Done o.

Definition byte_written n m p := store_bytes m (ptr_addr p) 8 (wrap S64 n).
Definition byte_value n d := byte_of (wrap S64 n) d.

Lemma byte_value_range n d : 0 <= byte_value n d < 256.
Proof. unfold byte_value, byte_of. apply Z.mod_pos_bound. lia. Qed.

(** ## The contents of the word

    An integer store replaces the primary bytes in its
    interval. It leaves every other byte unchanged and keeps
    the old region table and the [[aux]] slots. *)

Theorem byte_written_inside n m p i :
  0 <= i < 8 ->
  m_bytes (byte_written n m p) (ptr_addr p + i) = byte_value n i.
Proof. apply write_bytes_inside. Qed.

Theorem byte_written_outside n m p x :
  x < ptr_addr p \/ ptr_addr p + 8 <= x ->
  m_bytes (byte_written n m p) x = m_bytes m x.
Proof. apply write_bytes_outside. Qed.

Lemma byte_metadata n m p :
  m_regions (byte_written n m p) = m_regions m /\
  m_aux (byte_written n m p) = m_aux m.
Proof. now split. Qed.

Theorem byte_written_word n m p :
  load_bytes (byte_written n m p) (ptr_addr p) 8 = wrap S64 n.
Proof.
  change 8 with (Z.of_nat (size_bytes S64)).
  rewrite <- (read_at_load_bytes S64 (byte_written n m p) (ptr_addr p)).
  - change (read_at S64 (write_at S64 (m_bytes m) (ptr_addr p) (wrap S64 n))
      (ptr_addr p) = wrap S64 n).
    now rewrite read_write_at_same, wrap_wrap.
  - intros i Range. rewrite byte_written_inside by exact Range. apply byte_value_range.
Qed.

Lemma byte_written_load n m p d :
  0 <= d < 8 ->
  load_bytes (byte_written n m p) (ptr_addr p + d) 1 = byte_value n d.
Proof.
  intro Range.
  change (m_bytes (byte_written n m p) (ptr_addr p + d + 0) = byte_value n d).
  rewrite Z.add_0_r. exact (byte_written_inside _ _ _ _ Range).
Qed.

(** ## Reusing the write check

    A successful write keeps the interval inside a
    registered object. The object bound rules out wrapping
    when the second block adds the displacement. The
    original [[check]] then justifies the narrower read. *)

Lemma byte_grant_bounds m p :
  objects_fit (m_regions m) ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some ok ->
  0 <= ptr_addr p /\ ptr_addr p + 8 <= 2 ^ 48.
Proof.
  intros Fit Grant.
  unfold access_res, cap_access_res in Grant.
  destruct (ptr_cap p) as [|base|base| | | | ]; try discriminate;
    destruct (object_region base (m_regions m)) as [reg|] eqn:Here; try discriminate;
    destruct ((_ <=? _) && (_ <=? _)) eqn:Inside; try discriminate.
  rewrite andb_true_iff, !Z.leb_le in Inside.
  specialize (Fit _ _ Here). lia.
Qed.

Lemma byte_read_grant n d m p :
  0 <= d < 8 -> objects_fit (m_regions m) ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some ok ->
  raw_address (ptr_addr p) d = ptr_addr p + d /\
  access_res (byte_written n m p) (ptr_addr p + d) (ptr_cap p) 1 Read 1 = Some ok.
Proof.
  intros Range Fit Grant. pose proof (byte_grant_bounds _ _ Fit Grant) as Bounds.
  assert (Zero : raw_address (ptr_addr p) 0 = ptr_addr p).
  { unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. lia. }
  assert (Offset : raw_address (ptr_addr p) d = ptr_addr p + d).
  { unfold raw_address. apply Z.mod_small. lia. }
  split; [exact Offset|]. rewrite <- Offset.
  apply (cap_access_covered (ptr_cap p) (m_regions m) (ptr_addr p) 0 8 Write 1 d 1 Read 1 Fit).
  - rewrite Zero. exact Grant.
  - lia.
  - lia.
  - lia.
  - lia.
  - reflexivity.
  - apply Z.mod_1_r.
  - reflexivity.
Qed.

Theorem byte_integer_load n d m p :
  0 <= d < 8 -> objects_fit (m_regions m) ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some ok ->
  int_load_res (LdNarrow Ub) W (byte_written n m p)
    (raw_address (ptr_addr p) d) (ptr_cap p) = Some (RVal (WInt (byte_value n d))).
Proof.
  intros Range Fit Grant.
  destruct (byte_read_grant n d m p Range Fit Grant) as [Offset Permit].
  unfold int_load_res. cbn [narrow_type fst].
  rewrite Offset, Permit.
  rewrite byte_written_load by exact Range.
  change (Some (RVal (WInt (byte_value n d mod 256 mod 2 ^ 32))) =
          Some (RVal (WInt (byte_value n d)))).
  pose proof (byte_value_range n d) as Bounds.
  rewrite (Z.mod_small _ _ Bounds). now rewrite Z.mod_small by lia.
Qed.
