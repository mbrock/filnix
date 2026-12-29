(** A pointer load uses the [[lower]] word to locate
    the shadow array. To justify a read from that array
    we must know which object supplied the earlier range
    check. A span covering the same primary address through
    a different root cannot supply this evidence.

    We compare the root named by a span with the origin
    of the current lower word. A successful comparison
    gives permission for a pointer-sized read through
    that very root, including its alignment. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory Validate Runtime Coverage.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64NativeHeader Amd64NativeObject Amd64NativeHeap Amd64PointerCheck
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims
  Amd64AuditSpans Amd64AuditAccess.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Matching both pointer words

    The accumulator holds the address. The lower word in
    [%rcx] must be an unmodified input root. The span can
    authorize a larger read or write, provided it covers
    all eight bytes at the required alignment. *)

Definition shadow_span root start c :=
  gpr_eqb root (claim_root c) && covers start 8 Read 8 c.

Definition shadow_ready k :=
  match known_reg (words k) RCX, known_reg (words k) RAX with
  | Some (Origin root d),Some start =>
      (d =? 0) && existsb (shadow_span root start) (claims k)
  | _,_ => false
  end.

Definition pointer_grant a w root p :=
  In root (root_registers a) /\
  access_res (objects w) p (authority w root) 8 Read 8 = Some ok.

Lemma shadow_span_sound a w root start c :
  well_placed a w -> claim_holds a w c -> shadow_span root start c = true ->
  pointer_grant a w root (word_of (initial w) start).
Proof.
  intros Layout Claim Test. unfold shadow_span in Test.
  rewrite andb_true_iff, gpr_eqb_eq in Test. destruct Test as [-> Test].
  destruct start as [src d], c as [|r [base lo] n need al]; [discriminate|].
  destruct Claim as (Root & _ & _ & _ & Pass).
  split; [exact Root|]. cbn [covers] in Test.
  rewrite !andb_true_iff, gpr_eqb_eq, !Z.leb_le, !Z.ltb_lt, !Z.eqb_eq in Test.
  destruct Test as (((((((<- & Begin) & End) & Size) & Positive) & Align) & Delta) & Rights).
  apply (cap_access_covered _ _ (get_reg S64 src (initial w)) lo (lo+n) need al d
    _ _ _ (addresses_fit _ _ Layout)); try assumption.
  now replace (lo+n-lo) with n by lia.
Qed.

Lemma matched_span a w k v :
  well_placed a w -> holds_all a w k v -> shadow_ready k = true ->
  exists root, get_reg S64 RCX v = root_word w root /\
    pointer_grant a w root (get_reg S64 RAX v).
Proof.
  intros Layout Known Test. unfold shadow_ready in Test.
  destruct (known_reg (words k) RCX) as [[root d]|] eqn:Base; [|discriminate].
  destruct (known_reg (words k) RAX) as [start|] eqn:Address; [|discriminate].
  rewrite andb_true_iff, Z.eqb_eq, existsb_exists in Test.
  destruct Test as (-> & c & Member & Coverage).
  exists root. split; [exact (root_in_register _ _ _ _ _ Known Base)|].
  destruct Known as (_ & Regs & _ & Claims).
  rewrite (holds_reg _ _ _ Regs _ _ Address).
  exact (shadow_span_sound _ _ _ _ _ Layout (proj1 (Forall_forall _ _) Claims c Member) Coverage).
Qed.

(** ## The primary word lies inside its own object

    A null capability cannot grant this read. We recover
    the exact object bounds and the alignment that the
    runtime requires for the associated shadow slot. *)

Lemma pointer_region a w root p :
  well_placed a w -> pointer_grant a w root p ->
  exists obj,
    object_region (root_id w root) (m_regions (objects w)) = Some obj /\
    root_word w root <= p /\ p + 8 <= r_end obj /\ p mod 8 = 0.
Proof.
  intros Layout (Root & Pass). pose proof (access_aligned _ _ _ _ _ _ Pass) as Aligned.
  unfold root_id. destruct (entry_roots _ _ Layout _ Root) as [|base reg Region]; [discriminate|].
  exists reg. split; [unfold object_cap; destruct (read_only w base); exact Region|].
  unfold object_cap in Pass. destruct (read_only w base);
    unfold access_res, cap_access_res in Pass; rewrite Region in Pass;
    destruct ((_ <=? _) && (_ <=? _)) eqn:Inside; try discriminate.
  all: rewrite andb_true_iff, !Z.leb_le in Inside; tauto.
Qed.

Lemma pointer_payload a w root p :
  well_placed a w -> pointer_grant a w root p -> admitted_payload a w p 8 Read 8.
Proof.
  intros Layout [Root Pass]. exact (root_payload _ _ _ _ _ _ _ Layout Root Pass).
Qed.
