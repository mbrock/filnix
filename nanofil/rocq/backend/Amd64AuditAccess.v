(** A permission covers an operand only when the machine
    accesses the right bytes. We compute the displacement
    relative to the original input word. The IR's range
    lemma then handles wraparound, alignment and write access.

    A load from a header uses different evidence. The lower
    bound must still come from a caller argument, and the
    checker must know that the lower bound is nonzero. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate Runtime Coverage.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64Access
  Amd64Guarded Amd64NativePolicy Amd64NativeHeader Amd64NativeObject Amd64NativeHeap Amd64AuditWorld
  Amd64AuditState Amd64AuditFacts Amd64AuditGuard
  Amd64AuditClaims Amd64NativeRenew Amd64AuditFindGuard Amd64LoopAttempt
  Amd64AuditSpans Amd64AuditEffect Amd64AuditDecode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Permission for a payload

    The successful check can cover more bytes than this
    instruction uses. A store can also justify a later read.
    The two addresses must have the same input register. *)

Definition covers start width need alignment c :=
  match start,c with
  | Origin src d, Span _ (Origin base lo) n r al =>
      gpr_eqb src base && (lo <=? d) && (d + width <=? lo + n) &&
      (0 <? width) && (0 <? alignment) && (al mod alignment =? 0) &&
      ((d-lo) mod alignment =? 0) && rights_allow r need
  | _,_ => false
  end.

Definition admitted_payload a w p n need alignment :=
  exists root reg,
    In root (root_registers a) /\
    object_region (root_id w root) (m_regions (objects w)) = Some reg /\
    root_word w root <= p /\ p + n <= r_end reg /\
    access_res (objects w) p (authority w root) n need alignment = Some ok.

Lemma addresses_fit a w :
  well_placed a w -> objects_fit (m_regions (objects w)).
Proof.
  intros Layout base reg Region. split; [|exact (small_objects _ _ Layout _ _ Region)].
  pose proof (header_bounds _ _ _ _ Layout Region). lia.
Qed.

Lemma root_payload a w root p n need alignment :
  well_placed a w -> In root (root_registers a) ->
  access_res (objects w) p (authority w root) n need alignment = Some ok ->
  admitted_payload a w p n need alignment.
Proof.
  intros Layout Root Pass.
  exists root. unfold root_id. destruct (entry_roots _ _ Layout _ Root) as [ |base reg Region].
  - discriminate Pass.
  - exists reg.
    split; [exact Root|]. split; [unfold object_cap; destruct (read_only w base); exact Region|].
    assert (Bounds : addr base <= p /\ p + n <= r_end reg).
    { unfold object_cap in Pass. destruct (read_only w base);
        unfold access_res, cap_access_res in Pass; rewrite Region in Pass;
        destruct ((_ <=? _) && (_ <=? _)) eqn:Inside; try discriminate.
      all: now rewrite andb_true_iff, !Z.leb_le in Inside. }
    exact (conj (proj1 Bounds) (conj (proj2 Bounds) Pass)).
Qed.

Theorem covers_sound a w start width need alignment c :
  well_placed a w -> claim_holds a w c ->
  covers start width need alignment c = true ->
  admitted_payload a w (word_of (initial w) start) width need alignment.
Proof.
  intros Layout Claim Test.
  destruct start as [src d], c as [|root [base lo] n r al]; [discriminate|].
  destruct Claim as (Root & _ & _ & _ & Pass).
  cbn [covers] in Test. rewrite !andb_true_iff, gpr_eqb_eq, !Z.leb_le,
    !Z.ltb_lt, !Z.eqb_eq in Test.
  destruct Test as (((((((<- & Begin) & End) & Size) & Positive) & Align) & Delta) & Rights).
  apply (root_payload _ _ root _ _ _ _ Layout Root).
  apply (cap_access_covered _ _ (get_reg S64 src (initial w)) lo (lo+n) r al d
    _ _ _ (addresses_fit _ _ Layout)); try assumption.
  now replace (lo+n-lo) with n by lia.
Qed.

Lemma payload_allowed a w p n need alignment :
  admitted_payload a w p n need alignment -> allowed a w p n need.
Proof.
  intros (root & reg & Grant & Found & Start & End & Pass).
  exact (InPayload _ _ _ _ _ _ _ _ Grant Found Start End Pass).
Qed.

Lemma payload_apart a w p n need alignment :
  well_placed a w -> admitted_payload a w p n need alignment ->
  p + n <= sp w - stack_depth a \/ sp w <= p.
Proof.
  intros Layout (root & reg & Grant & Found & Start & End & Pass).
  pose proof (frames_apart _ _ Layout _ _ Found). pose proof (root_address _ _ _ Layout Grant). lia.
Qed.

(** ## Permission for a header

    An instruction that reads metadata uses the input lower
    bound plus a negative displacement. The entire interval
    must remain in the sixteen bytes below the object. *)

Definition known_root cs root :=
  existsb (fun c => gpr_eqb root (claim_root c)) cs.

Lemma known_root_sound a w cs root :
  well_placed a w -> Forall (claim_holds a w) cs ->
  known_root cs root = true ->
  In root (root_registers a) /\
  exists reg, object_region (root_id w root) (m_regions (objects w)) = Some reg.
Proof.
  intros Layout All Known.
  unfold known_root in Known. apply existsb_exists in Known as (c & Member & Eq).
  apply gpr_eqb_eq in Eq. subst root. rewrite Forall_forall in All.
  destruct (All _ Member) as (Grant & Nonnull & _).
  split; [exact Grant|].
  unfold root_id. destruct (entry_roots _ _ Layout _ Grant) as [|b reg Found]; [contradiction|].
  exists reg. unfold object_cap. now destruct (read_only w b).
Qed.

Lemma header_allowed a w cs root d n :
  well_placed a w -> Forall (claim_holds a w) cs ->
  known_root cs root = true -> -16 <= d -> 0 < n -> d + n <= 0 ->
  allowed a w (word_of (initial w) (Origin root d)) n Read.
Proof.
  intros Layout All Known Lo Width Hi.
  destruct (known_root_sound _ _ _ _ Layout All Known) as [Root [reg Obj]].
  pose proof (header_bounds _ _ _ _ Layout Obj) as Range. rewrite (root_address _ _ _ Layout Root) in Range.
  change (allowed a w (wrap S64 (root_word w root + d)) n Read).
  assert (Mod : size_modulus S64 = 2 ^ 64) by reflexivity.
  rewrite wrap_small by lia. eapply InHeader; [reflexivity|exact Root|exact Obj|lia|lia].
Qed.
