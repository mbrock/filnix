(** A full and a partial bounds check differ in what
    the machine must test. They consume the same
    access in the IR and give the continuation the
    same permission. We separate this common part of
    the proof from the omitted comparison. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate Evidence Walk Sites Single.
From Backend Require Import Plan Amd64FullCheck Amd64ProofMaps.
From Backend Require Export Amd64EmitExpand Amd64EmitPast.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Before instruction selection

    We retain the earlier proof name until we have
    accounted for a [[half_check|half check]]. Fusion
    drops that name and keeps only the bound that
    the machine must test. *)

Definition provenance := option (bound * name).

Definition test_bound (src : provenance) := option_map fst src.

Definition test_opcode (side : option bound) n r al :=
  match side with
  | None => Check 0 n r al
  | Some bd => HalfCheck bd 0 n r al
  end.

Definition prepares (src : provenance) q p n r al i :=
  match src with
  | None => expands q p 0 n r al i
  | Some (side,earlier) => i = half_site q side 0 n r al earlier p
  end.

Definition test_args (src : provenance) p :=
  match src with
  | None => [p]
  | Some (_,earlier) => [Tmp earlier;p]
  end.

Lemma prepared_test src q p n r al i :
  prepares src q p n r al i ->
  Fuse.prepared_check i = Let q A (test_opcode (test_bound src) n r al) (test_args src p).
Proof. destruct src as [[side earlier]|]; cbn [prepares]; [intros ->; reflexivity|auto]. Qed.

Lemma test_fact src q p n r al i :
  prepares src q p n r al i ->
  check_fact i = Some (mkFact q p 0 n r al).
Proof.
  intro Test. rewrite <- prepared_fact, (prepared_test _ _ _ _ _ _ _ Test).
  now destruct src as [[side earlier]|].
Qed.

Lemma test_raw src q p n r al i :
  prepares src q p n r al i -> raw_access i = None.
Proof.
  destruct src as [[side earlier]|]; cbn [prepares].
  - intros ->. reflexivity.
  - apply expanded_raw.
Qed.

Lemma test_consumer src q p n r al i storage other place :
  prepares src q p n r al i -> Fuse.proven_access storage i other place = None.
Proof.
  intro Test. rewrite <- prepared_access, (prepared_test _ _ _ _ _ _ _ Test).
  now destruct src as [[side earlier]|].
Qed.

Lemma test_reuse src q p n r al i :
  prepares src q p n r al i -> Fuse.reusable i = None.
Proof.
  destruct src as [[side earlier]|]; cbn [prepares].
  - intros ->. reflexivity.
  - intro Test. destruct (expanded_input _ _ _ _ _ _ _ Test) as [->|Kind];
      [reflexivity|destruct Kind; reflexivity].
Qed.

Theorem validated_test md classes s i rest live tail after src q p n r al :
  valid_inst md classes i = true -> prepares src q p n r al i ->
  checked_inst_rest s i rest live = Some (tail,after) ->
  checked_inst_rest s (Let q A (Check 0 n r al) [p]) rest live = Some (tail,after).
Proof.
  intros Valid Test Step. destruct src as [[side earlier]|]; cbn [prepares] in Test.
  - subst i. unfold half_site, checked_inst_rest in Step. cbn beta iota zeta in Step.
    destruct (lookup earlier (s_renews s)) as [[[[p1 low] high] align]|]; [|discriminate].
    destruct (pointer_distance (s_once s) p (Tmp p1)) as [d|]; [|discriminate].
    destruct (half_known _ _ _ _ _ _); [|discriminate].
    destruct rest as [|a rest]; [discriminate|].
    cbn [checked_inst_rest negb] in Step |- *.
    destruct (proof_use _ _ _ _ _ _); [exact Step|discriminate].
  - exact (expanded_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid Test Step).
Qed.


(** ## Fusing the pair

    Each test consumes one access and stores the
    pointer under the new proof name. The destination
    of a load may then invalidate other entries. *)

Lemma test_without_consumer src q p n r al i single pr :
  prepares src q p n r al i ->
  Fuse.fused_step single pr (Fuse.prepared_check i) [] = None.
Proof.
  intro Test. rewrite (prepared_test _ _ _ _ _ _ _ Test).
  now destruct src as [[side earlier]|].
Qed.

Definition test_result src q p n r al j :=
  match Fuse.proven_access Fuse.Heap j q (AtValue p) with
  | Some a =>
      if Fuse.emitted_check (Check 0 n r al) && (Fuse.access_offset a =? 0) then
        Some (FFused (test_opcode (test_bound src) n r al) a,true)
      else None
  | None => None
  end.

Theorem fused_test src q p n r al i single pr j rest :
  prepares src q p n r al i ->
  Fuse.fused_step single pr (Fuse.prepared_check i) (Fuse.prepared_check j :: rest) =
    test_result src q p n r al j.
Proof.
  intro Test. rewrite (prepared_test _ _ _ _ _ _ _ Test).
  unfold test_result. rewrite <- (prepared_access j).
  destruct src as [[side earlier]|]; unfold Fuse.fused_step;
    cbn [Fuse.reusable Fuse.fused_inst test_bound option_map fst test_opcode test_args];
    destruct (Fuse.proven_access _ _ _ _); reflexivity.
Qed.

Lemma test_update src q p n r al i fi pr :
  prepares src q p n r al i ->
  after_inst (Fuse.prepared_check i) fi pr =
    fold_left (fun table d => Fuse.proofs_kill (fst d) table) (finst_defs fi)
      (Fuse.proofs_add q p (Fuse.proofs_kill q pr)).
Proof.
  intro Test. rewrite (prepared_test _ _ _ _ _ _ _ Test).
  now destruct src as [[side earlier]|].
Qed.

Lemma test_stage src q p n r al i :
  prepares src q p n r al i ->
  checked_inst i = true /\
    match i with Let _ _ (Setjmp _) _ => true | _ => false end = false.
Proof.
  destruct src as [[side earlier]|]; cbn [prepares].
  - intros ->. now split.
  - intro Test. destruct (expanded_input _ _ _ _ _ _ _ Test) as [->|Kind];
      [now split|destruct Kind; now split].
Qed.
