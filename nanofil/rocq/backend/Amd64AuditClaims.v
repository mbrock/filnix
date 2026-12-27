(** A later instruction can reuse a test if we can still
    name its pointer in terms of the caller's registers.
    These facts refer to the entry words. Changing a register
    cannot change the address an earlier check authorized.

    At a branch target we keep only facts that hold on every
    incoming edge. A later use must also establish that its
    own operand agrees with those facts. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64Access
  Amd64Guarded Amd64NativePolicy Amd64NativeHeader Amd64NativeObject Amd64NativeHeap Amd64AuditWorld
  Amd64AuditState Amd64AuditFacts Amd64AuditGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Describing an earlier check

    A null test can justify reading a header. A successful
    bounds check also justifies an interval in the payload.
    We keep the permission and required alignment with it. *)

Inductive claim :=
| Nonzero (root : gpr)
| Span (root : gpr) (start : origin) (width : Z) (need : rights) (align : Z).

Definition claim_root c :=
  match c with Nonzero r | Span r _ _ _ _ => r end.

Definition claim_holds a w c :=
  let r := claim_root c in
  In r (root_registers a) /\ root_word w r <> 0 /\
  match c with
  | Nonzero _ => True
  | Span root start width need al =>
      0 < width /\ 0 < al /\
      access_res (objects w) (word_of (initial w) start)
        (authority w root) width need al = Some ok
  end.

Definition claim_eqb c d :=
  match c,d with
  | Nonzero r, Nonzero r' => gpr_eqb r r'
  | Span r o n k al, Span r' o' n' k' al' =>
      gpr_eqb r r' && origin_eqb o o' && (n =? n') &&
      rights_eqb k k' && (al =? al')
  | _,_ => false
  end.

Lemma claim_eqb_eq c d : claim_eqb c d = true <-> c = d.
Proof.
  destruct c,d; try (split; discriminate).
  - cbn [claim_eqb]. rewrite gpr_eqb_eq. split; congruence.
  - cbn [claim_eqb]. rewrite !andb_true_iff, gpr_eqb_eq, origin_eqb_eq, !Z.eqb_eq.
    destruct need,need0; cbn [rights_eqb]; intuition congruence.
Qed.

Definition knows cs c := existsb (claim_eqb c) cs.

Lemma knows_spec cs c : knows cs c = true <-> In c cs.
Proof.
  unfold knows. rewrite existsb_exists. split.
  - intros (d & InD & Eq). now apply claim_eqb_eq in Eq as ->.
  - intro Here. exists c. now rewrite claim_eqb_eq.
Qed.

(** ## States at control flow joins

    Each program point has a table of word origins and a list
    of established claims. The table can drop facts along an
    edge. It cannot assert a new fact at a join. *)

Record knowledge := Knowledge {
  words : facts;
  claims : list claim
}.

Definition starts := Knowledge initial_facts [].

Definition weaker from to :=
  facts_weaken (words from) (words to) &&
  forallb (knows (claims from)) (claims to).

Definition common x y :=
  Knowledge (facts_meet (words x) (words y))
    (filter (knows (claims y)) (claims x)).

Definition holds_all a w k v :=
  intact a w v /\
  holds (initial w) v (words k) /\ slots_inside (stack_depth a) (words k) /\
  Forall (claim_holds a w) (claims k).

Lemma starts_sound a w : holds_all a w starts (initial w).
Proof.
  split; [apply preserves_same; reflexivity|].
  split; [apply initial_holds|]. split; [apply initial_inside|constructor].
Qed.

Lemma weaker_sound a w k k' v :
  holds_all a w k v -> weaker k k' = true -> holds_all a w k' v.
Proof.
  intros (Safe & Reg & Slots & TrueClaims).
  unfold weaker. rewrite andb_true_iff, forallb_forall.
  intros [Facts Subset]. split; [exact Safe|].
  split; [eapply facts_weaken_sound; eassumption|].
  split; [eapply facts_weaken_inside; eassumption|].
  rewrite Forall_forall in *. intros c Member. apply TrueClaims, knows_spec, Subset, Member.
Qed.

Lemma common_left x y : weaker x (common x y) = true.
Proof.
  unfold weaker, common. cbn [words claims]. rewrite andb_true_iff, forallb_forall.
  split; [apply facts_meet_left|].
  intros c H. apply filter_In in H. now apply knows_spec.
Qed.

Lemma common_right x y : weaker y (common x y) = true.
Proof.
  unfold weaker, common. cbn [words claims]. rewrite andb_true_iff, forallb_forall.
  split; [apply facts_meet_right|].
  intros c H. now apply filter_In in H.
Qed.

Definition add_claim k c :=
  if knows (claims k) c then k else Knowledge (words k) (c :: claims k).

Lemma add_claim_sound a w v k c :
  holds_all a w k v -> claim_holds a w c -> holds_all a w (add_claim k c) v.
Proof.
  intros Known Valid. unfold add_claim. destruct (knows _ _); [exact Known|].
  destruct Known as (Safe & Reg & Slots & Others). split; [exact Safe|].
  split; [exact Reg|]. split; [exact Slots|]. now constructor.
Qed.
