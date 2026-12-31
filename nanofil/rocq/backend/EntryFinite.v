(** The debugger sees only the mapped suffix of the stack. We check
    the thread and the address arithmetic separately so that the
    remaining stack promise has an exact interval. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Values Memory Runtime.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine SelectRep SelectTerms.
From Backend Require Import HeapCheck Frozen Physical.
Open Scope Z_scope.

Definition fit r := (0 <=? addr (r_id r)) && (r_end r <=? 2^48) &&
  match r_life r with Live => true | Freed => false end.
Lemma regions rs : forallb fit rs = true -> objects_fit rs /\ freed_empty rs.
Proof.
  induction rs as [|r rs IH]; [split; intros b obj E; discriminate|].
  cbn [forallb]. rewrite andb_true_iff. intros [Good Rest].
  unfold fit in Good. rewrite !andb_true_iff,Z.leb_le,Z.leb_le in Good.
  destruct (IH Rest) as [Fit Empty]. split; intros b obj E; cbn [object_region] in E;
    destruct (oid_eqb (r_id r) b) eqn:B; try solve [eauto].
  - apply oid_eqb_eq in B. injection E as <-. now rewrite <- B.
  - injection E as <-. intros Dead. rewrite Dead in Good. intuition discriminate.
Qed.

Lemma canonical data hs s : LocatedMemory.canonical_memory (memory data hs s).
Proof.
  intro a. change (0 <= byte_at s a < 256). unfold byte_at. destruct (M.find _ _); [|lia].
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply (Z.mod_pos_bound _ (2^8)); lia.
Qed.

Definition layout v :=
  (0 <=? low v) && (tls v + 640 <=? low v) && (limit v <=? stack v) &&
  (stack v mod 16 =? 8) && (stack v + 8 <=? size_modulus S64) &&
  every (tls v) (tls v+24) (mapped v) && every (tls v+128) (tls v+640) (mapped v).

Lemma space c ro : let v := call_machine c in layout v = true -> backed v ->
  limit v <= stack v /\ stack v mod 16 = 8 /\ stack v + 8 <= size_modulus S64 /\
  inline_space c /\ backing (limit v - stack_slack) (Amd64AuditWorld.World v (call_memory c) ro (fun _ => CNone)).
Proof.
  intros v. unfold layout. rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq.
  intros [[[[[[L T] S] Align] High] Tls] CC] Pages.
  change (0 <= limit v - stack_slack) in L. change (tls v + 640 <= limit v - stack_slack) in T.
  refine (conj S (conj Align (conj High (conj _ _)))).
  - unfold inline_space. fold v. split; [unfold stack_slack in *; lia|].
    intros x X. unfold cc,cc_at in X. split; [exact (at_byte _ _ _ CC x X)|lia].
  - split; [exact L|]. split; [left; change (tls v + 24 <= limit v - stack_slack); lia|].
    intros x [X|X]; [exact (Pages x X)|exact (at_byte _ _ _ Tls x X)].
Qed.
