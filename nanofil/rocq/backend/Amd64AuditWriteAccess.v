(** The IR can justify one store with two checks.
    A read at the destination established its bounds.
    A write elsewhere established that the same
    [[capability]] permits writes. The assembly
    checker can use both facts when they are still
    available on every incoming path.

    We keep the original range and alignment.
    Only the right to write applies across the
    object. Two registers holding the same address
    do not by themselves establish that right. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Machine Amd64AuditWorld Amd64AuditState
  Amd64AuditClaims Amd64AuditAccess.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition has_writer cs r :=
  exists start n al, In (Span r start n Write al) cs.

Definition writer_in roots r := existsb (gpr_eqb r) roots.

Lemma writer_in_spec roots r : writer_in roots r = true <-> In r roots.
Proof.
  unfold writer_in. rewrite existsb_exists. split.
  - intros (q & Here & Eq). now apply gpr_eqb_eq in Eq as ->.
  - intro Here. exists r. split; [exact Here|apply gpr_eqb_refl].
Qed.

(** The list of roots has at most one entry per
    register. A check for a large set of claims can
    scan the claims once for writers and once for
    ranges. *)

Fixpoint write_roots cs seen :=
  match cs with
  | [] => seen
  | Span r _ _ Write _ :: tail =>
      write_roots tail (if writer_in seen r then seen else r :: seen)
  | _ :: tail => write_roots tail seen
  end.

Lemma insert_writer seen r q :
  In q (if writer_in seen r then seen else r :: seen) <-> r = q \/ In q seen.
Proof.
  destruct (writer_in seen r) eqn:Here; [|reflexivity].
  apply writer_in_spec in Here. split; [auto|]. intros [<-|H]; assumption.
Qed.

Lemma head_writer c cs r :
  has_writer (c :: cs) r <->
  (match c with Span q _ _ Write _ => q = r | _ => False end) \/ has_writer cs r.
Proof.
  split.
  - intros (p & n & al & [->|Found]); [now left|]. right. now exists p,n,al.
  - intros [First|(p & n & al & Found)].
    + destruct c as [q|q start n [] al]; try contradiction. subst q.
      exists start,n,al. now left.
    + exists p,n,al. now right.
Qed.

Lemma write_roots_spec cs seen r :
  In r (write_roots cs seen) <-> In r seen \/ has_writer cs r.
Proof.
  revert seen. induction cs as [|c cs IH]; intro seen.
  - cbn [write_roots]. split; [auto|]. intros [InList|(p & n & al & [])]. assumption.
  - rewrite head_writer. destruct c as [q|q start n [] al]; cbn [write_roots];
      rewrite IH, ?insert_writer; tauto.
Qed.

Lemma write_roots_nodup cs seen : NoDup seen -> NoDup (write_roots cs seen).
Proof.
  revert seen. induction cs as [|c cs IH]; intros seen Unique; [exact Unique|].
  destruct c as [q|q start n [] al]; cbn [write_roots]; apply IH; try assumption.
  destruct (writer_in seen q) eqn:Here; [exact Unique|].
  constructor; [|exact Unique]. intro Found. apply writer_in_spec in Found. congruence.
Qed.

(** ## Combining the two claims

    The second check must use the same capability
    root. A successful write proves that this root
    represents a writable object. Its access test
    therefore treats reads and writes identically. *)

Definition as_write c :=
  match c with
  | Span root start n _ al => Span root start n Write al
  | _ => c
  end.

Lemma claim_for_write a w cs c :
  well_placed a w -> Forall (claim_holds a w) cs ->
  In c cs -> has_writer cs (claim_root c) -> claim_holds a w (as_write c).
Proof.
  intros Layout Claims Here (p & n & al & Written).
  rewrite Forall_forall in Claims.
  pose proof (Claims c Here) as Valid.
  destruct c as [r|r start width need alignment]; [exact Valid|].
  destruct (Claims _ Written) as (Root & _ & _ & _ & WriteOk).
  pose proof (payload_grant _ _ _ _ _ _ Layout Root WriteOk) as Object.
  destruct Valid as (Member & Nonzero & Wide & Aligned & ReadOk).
  split; [exact Member|]. split; [exact Nonzero|].
  split; [exact Wide|]. split; [exact Aligned|].
  cbn [as_write claim_root] in Object, ReadOk |- *.
  rewrite Object in ReadOk |- *. exact ReadOk.
Qed.

Definition joined_write start width need alignment cs :=
  match need with
  | Read => false
  | Write =>
      let roots := write_roots cs [] in
      existsb (fun c => covers start width Write alignment (as_write c) &&
        writer_in roots (claim_root c)) cs
  end.

Lemma joined_write_spec start width need alignment cs :
  joined_write start width need alignment cs = true <->
  need = Write /\ exists c, In c cs /\
    covers start width Write alignment (as_write c) = true /\
    has_writer cs (claim_root c).
Proof.
  destruct need; [split; [discriminate|intros [Eq _];discriminate]|].
  cbn [joined_write]. rewrite existsb_exists. split.
  - intros (c & Here & Test). rewrite andb_true_iff, writer_in_spec, write_roots_spec in Test.
    destruct Test as [Range [[]|Writer]]. split; [reflexivity|]. exists c. auto.
  - intros [_ (c & Here & Range & Writer)]. exists c. split; [exact Here|].
    rewrite andb_true_iff, writer_in_spec, write_roots_spec. auto.
Qed.

Theorem joined_write_sound a w start width need alignment cs :
  well_placed a w -> Forall (claim_holds a w) cs ->
  joined_write start width need alignment cs = true ->
  admitted_payload a w (word_of (initial w) start) width need alignment.
Proof.
  intros Layout Claims Joined.
  apply joined_write_spec in Joined as [-> (c & Here & Range & Writer)].
  exact (covers_sound _ _ _ _ _ _ _ Layout
    (claim_for_write _ _ _ _ Layout Claims Here Writer) Range).
Qed.

Lemma joined_write_more start width need alignment cs more :
  incl cs more ->
  joined_write start width need alignment cs = true ->
  joined_write start width need alignment more = true.
Proof.
  rewrite !joined_write_spec. intros Sub [-> (c & Here & Range & p & n & al & Writer)].
  split; [reflexivity|]. exists c. split; [now apply Sub|]. split; [exact Range|].
  exists p,n,al. now apply Sub.
Qed.

(** ## Keeping the fast path

    We look for a single covering claim first. Only
    a write that fails that test needs the list of
    roots. Both tests give the same semantic guarantee. *)

Definition spans_allow start width need alignment cs :=
  if existsb (covers start width need alignment) cs then true
  else joined_write start width need alignment cs.

Lemma direct_span start width need alignment cs :
  existsb (covers start width need alignment) cs = true ->
  spans_allow start width need alignment cs = true.
Proof. unfold spans_allow. now intros ->. Qed.

Theorem spans_allow_sound a w start width need alignment cs :
  well_placed a w -> Forall (claim_holds a w) cs ->
  spans_allow start width need alignment cs = true ->
  admitted_payload a w (word_of (initial w) start) width need alignment.
Proof.
  intros Layout Claims. unfold spans_allow.
  destruct (existsb _ _) eqn:Direct; [|exact (joined_write_sound _ _ _ _ _ _ _ Layout Claims)].
  intros _. apply existsb_exists in Direct as (c & Here & Test).
  apply Forall_forall with (x := c) in Claims; [|exact Here].
  exact (covers_sound _ _ _ _ _ _ _ Layout Claims Test).
Qed.

Lemma spans_allow_more start width need alignment cs more :
  incl cs more ->
  spans_allow start width need alignment cs = true ->
  spans_allow start width need alignment more = true.
Proof.
  intro Sub. unfold spans_allow.
  destruct (existsb _ more) eqn:Miss; [auto|].
  destruct (existsb _ cs) eqn:Direct; [|exact (joined_write_more _ _ _ _ _ _ Sub)].
  apply existsb_exists in Direct as (c & Here & Test).
  assert (Accept : existsb (covers start width need alignment) more = true).
  { apply existsb_exists. exists c. split; [now apply Sub|exact Test]. }
  congruence.
Qed.

Example combine_read_write :
  let first := Span RCX (Origin RDX 0) 8 Read 1 in
  let next := Span RCX (Origin RDX 1) 8 Write 1 in
  let put := spans_allow (Origin RDX 0) 8 Write 1 in
  put [first] = false /\ put [next] = false /\ put [first;next] = true /\
  put [first; Span R9 (Origin RDX 1) 8 Write 1] = false /\
  spans_allow (Origin RDX (-1)) 8 Write 1 [first;next] = false /\
  spans_allow (Origin RDX 0) 9 Write 1 [first;next] = false /\
  spans_allow (Origin RDX 0) 8 Write 8 [first;next] = false.
Proof. vm_compute. repeat split. Qed.
