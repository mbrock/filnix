(** We follow the links and read each frame's own saved origin. An
    ordinary slot counts only when the descriptor and the machine's
    mapping agree that the collector can read it. *)
From Stdlib Require Import List Bool ZArith Lia.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Procedure SelectStack SelectRuntime.
From Backend Require Import Frozen.
Import ListNotations.
Open Scope Z_scope.

Definition positions (fs : list Frozen.frame) := map (fun '(p,_,_,_,_,_) => p) fs.
Definition origin v p := word_at v (p+8).
Definition slot_address p (n : nat) := p+16+8*Z.of_nat n.
Definition count v p := let info := word_at v (origin v p) in
  read_at S32 (bytes v) (info+16) - read_at S32 (bytes v) (info+36) - read_at S32 (bytes v) (info+40).
Definition scan v p := map (fun n => word_at v (slot_address p n)) (seq 0 (Z.to_nat (count v p))).
Definition good v p := let o := origin v p in let info := word_at v o in
  accessible S64 p v && accessible S64 (p+8) v && negb (o =? 0) && accessible S64 o v &&
  accessible S32 (info+16) v && accessible S32 (info+36) v && accessible S32 (info+40) v &&
  (0 <=? count v p) && (read_at S32 (bytes v) (info+40) =? 0) &&
  (get_reg S64 RSP v + 8 <=? p) && (get_reg S64 RDI v + 640 <=? p) &&
  forallb (fun n => accessible S64 (slot_address p n) v) (seq 0 (Z.to_nat (count v p))).

Lemma chain v ps : linked_prefix v 0 (top v) ps ->
  forall p o, linked_frame v (saved_origin v) p o <-> In p ps /\ o = origin v p.
Proof.
  intro Prefix. assert (Next : forall h xs, linked_prefix v 0 h xs -> h <> 0 -> In h xs).
  { intros h [|x xs]; cbn; intuition congruence. }
  assert (Pop : forall h xs, linked_prefix v 0 h xs -> forall p, In p xs ->
    word_at v p <> 0 -> In (word_at v p) xs).
  { intros h xs. revert h. induction xs as [|a xs IH]; [intros h H p I; contradiction|].
    intros h (_ & _ & T) p [<-|I] NZ; right; [eapply Next; eassumption|eapply IH; eassumption]. }
  assert (Saved : top v <> 0 -> saved_origin v = origin v (top v)).
  { intro E. unfold saved_origin. now rewrite (proj2 (Z.eqb_neq _ _) E). }
  intros p o. split.
  - intro Link. induction Link as [NZ|q a Link [I _] NZ].
    + split; [now apply Next|now apply Saved].
    + split; [eapply Pop; eassumption|reflexivity].
  - intros [I ->]. assert (All : forall xs h, linked_prefix v 0 h xs ->
      (h <> 0 -> linked_frame v (saved_origin v) h (origin v h)) ->
      In p xs -> linked_frame v (saved_origin v) p (origin v p)).
    { induction xs as [|x xs IH]; [intros h T C Bad; contradiction|].
      intros h (-> & NZ & T) C [<-|J]; [apply C; assumption|].
      eapply IH; [exact T| |exact J]. intro N.
      exact (parent v (top v) (saved_origin v) x (origin v x) (C NZ) N). }
    eapply All; [exact Prefix| |exact I]. intro NZ. rewrite <- Saved by assumption. now constructor.
Qed.

Definition verified v fs := linked_prefix v 0 (top v) (positions fs) /\
  forallb (good v) (positions fs) = true /\
  flat_map (scan v) (positions fs) = roots fs [].

Lemma exact_slots w v fs : verified v fs ->
  (forall p, In p (positions fs) -> listed w (origin v p) (word_at v (origin v p))) ->
  forall b, In b (roots fs []) <-> traced_slot w v (saved_origin v) b.
Proof.
  intros (Prefix & Good & <-) Listed b. rewrite in_flat_map. split.
  - intros (p & P & I). unfold scan in I. apply in_map_iff in I as (n & <- & N).
    rewrite forallb_forall in Good. specialize (Good p P). unfold good in Good.
    rewrite !andb_true_iff,negb_true_iff,Z.eqb_neq,forallb_forall in Good.
    exists p,(origin v p). split; [apply (chain _ _ Prefix); auto|]. split; [tauto|].
    split; [now apply Listed|]. exists (Z.of_nat n). split.
    + change (0 <= Z.of_nat n < count v p). apply in_seq in N. lia.
    + split; [exact (proj2 Good n N)|reflexivity].
  - intros (p & o & Path & _ & _ & i & Ord & _ & <-). apply (chain _ _ Prefix) in Path as [P ->].
    change (0 <= i < count v p) in Ord. exists p. split; [assumption|]. unfold scan.
    apply in_map_iff. exists (Z.to_nat i). split; [unfold slot_address; now rewrite Z2Nat.id by lia|apply in_seq; lia].
Qed.
