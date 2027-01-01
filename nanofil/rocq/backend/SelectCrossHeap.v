(** The caller may have reserved more stack than the callee can use.
    We show that restricting private writes to the callee's share
    leaves the same heap intact. The callee recovers each [[aux]]
    array address from its object's header. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Machine Amd64Flow Amd64File Amd64Procedure Gimso SelectRep
  Amd64Word Amd64Memory Amd64NativeHeap SelectHeap SelectFootprint SelectRuntime SelectRebind
  SelectContext SelectRebase.
Local Open Scope Z_scope.

Lemma same_arrays K m ro a v t : heap_on K m ro a v -> heap_on K m ro a t ->
  heap_on K m ro (arrays_of v) t.
Proof.
  intros Before After. constructor.
  - exact (headers_on _ _ _ _ _ After).
  - exact (disjoint_on _ _ _ _ _ After).
  - exact (payload_on _ _ _ _ _ After).
  - exact (mapped_on _ _ _ _ _ After).
  - intros b obj B O. unfold arrays_of. rewrite (proj2 (array_on _ _ _ _ _ Before b obj B O)).
    exact (array_on _ _ _ _ _ After b obj B O).
  - intros b obj B O x X d r D R. unfold in_array, arrays_of in X |- *.
    rewrite (proj2 (array_on _ _ _ _ _ Before b obj B O)) in X.
    rewrite (proj2 (array_on _ _ _ _ _ Before d r D R)). exact (space_on _ _ _ _ _ After b obj B O x X d r D R).
  - intros b obj B O. unfold arrays_of. rewrite (proj2 (array_on _ _ _ _ _ Before b obj B O)).
    exact (shadows_on _ _ _ _ _ After b obj B O).
  - exact (ends_aligned _ _ _ _ _ After).
  - assert (Box : forall b p q, K b -> box_at m (arrays_of v) t b p q -> box_at m a t b p q).
    { intros b p q B (obj & O & Rest). exists obj. split; [exact O|].
      unfold arrays_of in Rest. now rewrite (proj2 (array_on _ _ _ _ _ Before b obj B O)) in Rest. }
    intros b p q B At. destruct (boxes_on _ _ _ _ _ After b p q B (Box _ _ _ B At)) as [Space Unique].
    split.
    + intros d obj x D O X. unfold in_array,arrays_of. rewrite (proj2 (array_on _ _ _ _ _ Before d obj D O)).
      exact (Space d obj x D O X).
    + intros d y r D R. exact (Unique d y r D (Box _ _ _ D R)).
  - exact (special_headers _ _ _ _ _ After).
  - exact (special_unique _ _ _ _ _ After).
  - intros x X b obj B O. unfold in_array,box_at,arrays_of.
    rewrite (proj2 (array_on _ _ _ _ _ Before b obj B O)).
    exact (special_space _ _ _ _ _ After x X b obj B O).
Qed.

Section Call.
Variable F : context.
Variable w : world.
Variable c : function_call.
Let s := call_machine c.
Let base := outer F.
Let m := call_memory c.
Let K := kept F.
Let ro := readonly F.
Let a := arrays F.
Hypothesis Entry : entered F w c.

Lemma before : heap_on K m ro a s.
Proof.
  destruct Entry as (_ & _ & _ & _ & _ & _ & _ & _ & State & _).
  apply (storage _ _ _ _ _ _ _ State); [reflexivity|intros; split; reflexivity].
Qed.

Lemma private_inside_heap : private_heap s K m ro (arrays_of s) s.
Proof.
  intros t Map Change. apply (same_arrays _ _ _ _ _ _ before).
  pose proof (private_inside _ _ _ _ _ Entry Change) as Inside.
  destruct Entry as (_ & _ & _ & _ & _ & _ & _ & _ & State & _).
  exact (storage _ _ _ _ _ _ _ State t Map Inside).
Qed.

Lemma subreserved x : reserved s x -> reserved base x.
Proof.
  destruct Entry as (_ & _ & _ & _ & _ & Limit & TLS & Depth & _).
  unfold reserved, cc, cc_at, s, base. rewrite Limit,TLS. lia.
Qed.

Hypothesis Covered : forall x, outer_word s x -> reserved base x \/ outer_word base x.

Lemma subprotected (L : tracked) x : (forall b, L b -> K b) ->
  protected_word w s L m (arrays_of s) s x -> protected_word w base L m a s x.
Proof.
  intros Sub Word. destruct Word as [R|M|Frame|n g flag Entry' Range|g Pending Range|
    u b obj p lw Change B O Pos NZ Read Missing Range].
  - apply protect_reserved. now apply subreserved.
  - now apply protect_metadata.
  - destruct (Covered x Frame); auto using protect_reserved, protect_frame.
  - eapply protect_data; eassumption.
  - destruct Entry as (_ & _ & _ & _ & _ & _ & TLS & _). unfold s in Pending. rewrite TLS in Pending.
    eapply protect_pending; eassumption.
  - assert (Eq : arrays_of s b = a b) by exact (proj2 (array_on _ _ _ _ _ before _ _ (Sub b B) O)).
    rewrite Eq in NZ,Read. eapply (protect_shadow _ _ _ _ _ _ _ u b obj p lw); try eassumption.
    exact (private_inside _ _ _ _ _ Entry Change).
Qed.

Lemma cross_apart : protected_apart w s K m (arrays_of s) s.
Proof.
  intros x P b obj B O. pose proof (subprotected K x (fun _ H => H) P) as Old.
  assert (Eq : arrays_of s b = a b) by exact (proj2 (array_on _ _ _ _ _ before _ _ B O)).
  unfold in_array,box_at. rewrite Eq. destruct Entry as (_ & _ & _ & _ & _ & _ & _ & _ & State & _).
  exact (apart _ _ _ _ _ _ _ State x Old b obj B O).
Qed.

Lemma cross_rules : shadow_rules w s K m (arrays_of s) s.
Proof.
  assert (Old : forall lw cap, shadow_ref K m (arrays_of s) s lw cap -> shadow_ref K m a s lw cap).
  { intros lw cap (b & obj & p & B & O & Pos & NZ & Read & Cap).
    assert (Eq : arrays_of s b = a b) by exact (proj2 (array_on _ _ _ _ _ before _ _ B O)).
    rewrite Eq in NZ,Read. exists b,obj,p. auto 8. }
  pose proof Entry as (_ & _ & _ & _ & _ & _ & _ & _ & State & _).
  destruct (shadows _ _ _ _ _ _ _ State) as (Rules & Fn & Opaque & Auth & Clear). split.
  2: { split; [intros; apply Fn; now apply Old|]. split; [intros; apply Opaque; now apply Old|]. split; [exact Auth|].
       intros x X P. apply (Clear x X). exact (subprotected (plain (fun _ => False)) x (fun _ B => False_rect _ B) P). }
  intros lw b flag Ref. destruct (Rules _ _ _ (Old _ _ Ref)) as [Name Original].
  split; [exact Name|]. intro E. destruct (Original E) as (Access & Away & Others).
  split; [exact Access|]. split.
  - intros x X P. apply (Away x X). exact (subprotected (plain (fun _ => False)) x (fun _ B => False_rect _ B) P).
  - destruct Others as (Handles & Sep & Unique & SameRef). split; [exact Handles|]. split.
    + intros d cap R. exact (Sep _ _ (Old _ _ R)).
    + split; [exact Unique|]. intros d f R. exact (SameRef d f (Old _ _ R)).
Qed.
End Call.
