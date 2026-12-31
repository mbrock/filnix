(** The runtime must preserve the caller's [[frame]] even when it
    allocates a box. We check that a nonzero byte above the outgoing
    arguments survives two stores and both outcomes of a comparison. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64Flow Amd64Step Amd64NativeHeap Amd64Aux Amd64Published Amd64AuditTransfer Amd64AuditRegisters
  SelectTerms SelectHeap SelectFootprint SelectRep SelectRuntime BoxWitness BoxCalls BoxUpdates.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma high_same e x : 160 <= x -> bytes (output e) x = bytes (input e) x.
Proof.
  intro X. cbn [input output state mkMachine bytes]. destruct (Z.ltb_spec x 160); [lia|reflexivity].
Qed.
Lemma borrowed e c : call_machine c = lender -> borrowed_storage w c (helper (cas e)) (input e) (output e).
Proof.
  intro C. split; [reflexivity|]. split.
  - intros x _ _ [High _]. apply high_same. assert (Floor : 36864 <= stack (input e)) by (destruct e; vm_compute; easy).
    destruct (String.eqb _ _); lia.
  - split; [intros _ Apart; split; [|exact Apart]|].
    + split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
    + split; [reflexivity|]. split.
      { intros x Meta. split; [apply high_same; pose proof (arena_meta _ Meta); lia|reflexivity]. }
      split.
      { assert (Same : forall a, stack (input e) <= a -> same_word (input e) (output e) a).
        { intros a Lo. split; [|reflexivity]. apply read_at_agree. intros i R. apply high_same.
          assert (Floor : 36864 <= stack (input e)) by (destruct e; vm_compute; easy). lia. }
        split.
        2: { intros p o Link Bound _ q Aux _. apply Same. eapply storage_floor; [reflexivity| |exact Aux]. lia. }
        intros origin p o Link Bound. split; [apply Same; lia|]. split; [intro; apply Same; lia|].
        intros _ i [Lo _]. apply Same. lia. }
      split; [rewrite C; reflexivity|]. destruct (cas e); intros n g flag Bad; discriminate.
Qed.
Lemma invoke e n : call_helper link n (input e) = Some (output e).
Proof. destruct e; reflexivity. Qed.
Lemma complete : honest w link.
Proof.
  constructor; try (unfold contract; intros; discriminate); try (intros; discriminate).
  all: try solve [unfold contract; intros; match goal with H : valid_call _ _ _ |- _ => destruct H as (e & Bad & _); destruct e; discriminate end].
  - exact (linked_origins _ _ arena_honest).
  - reflexivity.
  - intros v m [_ [e [out ->]]]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|reflexivity].
  - intros v t H. destruct (checked_valid _ _ _ H) as (e & Bad & _). destruct e; discriminate.
  - intros name Report v t (e & -> & _). unfold reporter in Report. destruct (cas e);
      repeat destruct Report as [Bad|Report]; try discriminate; contradiction.
  - intros name Partial v t (e & -> & ->) Call. rewrite invoke in Call. injection Call as <-.
    destruct (thread e) as [[Regs _] _]. exact Regs.
  - intros c n v t Input Loan Call. destruct (checked_valid _ _ _ Input) as (e & -> & ->).
    rewrite invoke in Call. injection Call as <-. exact (borrowed e c Loan).
  - intros c n v t Input Loan Call _ x X. destruct (checked_valid _ _ _ Input) as (e & -> & ->).
    rewrite invoke in Call. injection Call as <-. split; [apply high_same; change (176 <= x < 184) in X; lia|reflexivity].
  - intros name v _. reflexivity.
  - exact (updates false).
  - exact (updates true).
Qed.
(** The byte at 37016 lies above the helper caller's frame. A freed
    stack object still claims it in the region table, so the ordinary
    loan rule cannot protect it. *)
Lemma not_private e : ~ private_byte w (helper (cas e)) (input e) 37016.
Proof.
  intros [_ [_ H]]. destruct (cas e) in H;
    destruct H as (m & [-> _] & Outside);
    pose proof (proj1 (Outside gone old_frame ltac:(destruct e; reflexivity))) as Bad;
    vm_compute in Bad; intuition discriminate.
Qed.
Theorem calls : honest w link /\ arrays_of (input Create) id = 0 /\ arrays_of (output Create) id = 96 /\
  private (registered_frame w) 176 /\ ~ lent caller 176 /\
  (forall e, ~ private_byte w (helper (cas e)) (input e) 37016 /\
    reg64_at (input e) RBP + 16 <= 37016 /\ limit (call_machine caller) - stack_slack <= 37016 /\
    stack (input e) + (if cas e then 16 else 0) <= 37016 < stack (call_machine caller) + 8 /\
    ~ (tls (call_machine caller) <= 37016 < tls (call_machine caller) + 24) /\
    bytes (input e) 37016 = 173 /\ bytes (output e) 37016 = 173) /\
  exercise Create /\ exercise Overwrite /\ exercise Miss /\ exercise Hit.
Proof.
  split; [exact complete|]. split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; easy|]. split.
  - unfold lent,cc,cc_at. change (call_machine caller) with lender. destruct bounds as [L [T S]]. rewrite L,T,S. lia.
  - split; [intro e; split; [apply not_private|destruct e; vm_compute; intuition discriminate]|].
    split; [apply actual|]. split; [apply actual|]. split; apply actual.
Qed.
