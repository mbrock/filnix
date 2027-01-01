(** Publishing a global adds an object to the retained heap. The
    runtime must keep a caller's slot separate from that object even
    when the slot contains a null pointer and contributes no root. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks
  Amd64NativeHeap Amd64Procedure Amd64File Amd64Published Amd64GetterCold SelectTerms SelectHeap SelectFootprint SelectRep SelectRuntime.
Import ListNotations PublishedData.
Local Open Scope Z_scope.

Definition slot := Footprint (fun x => 131472 <= x < 131480) (fun p cap => p = 131472 /\ cap = CNone).
Definition start := mkFunctionCall (call_label caller) ArenaEntry.f [] memory ArenaEntry.s.
Definition w := SelectRuntime.World (valid_call model) (borrows model) (fun _ m => m = memory)
  (lock_state model) (getter_pair model) table [] 2064 (fun _ => None) (fun _ => False) (issued model) (fun _ => None) (fun _ => false) [] slot (0,0).

Lemma only b r : object_region b (m_regions memory) = Some r -> b = global_id 64 /\ r = obj.
Proof.
  cbn [memory m_regions object_region obj r_id]. destruct (oid_eqb (global_id 64) b) eqn:E; [apply oid_eqb_eq in E; intuition congruence|discriminate].
Qed.

Lemma storage ro : ro (global_id 64) = false -> private_heap ArenaEntry.s (SelectFootprint.plain (fun _ => True)) memory ro (fun _ => 0) state.
Proof.
  intros Flag t Map Change. apply heap_on_all. eapply heap_outside; [|exact Map|].
  - destruct published_hit as (_ & _ & _ & _ & Heap). constructor.
    + intros b r Found. destruct (only _ _ Found) as [-> ->]. rewrite Flag. exact (headers_on _ _ _ _ _ Heap (global_id 64) obj I eq_refl).
    + intros b r d other. exact (disjoint_on _ _ _ _ _ Heap b r d other I I).
    + intros b r. exact (payload_on _ _ _ _ _ Heap b r I).
    + intros b r. exact (mapped_on _ _ _ _ _ Heap b r I).
    + intros b r. exact (array_on _ _ _ _ _ Heap b r I).
    + intros b r _ x [Bad _]. contradiction.
    + intros b r _ a _. reflexivity.
    + intros b r. exact (ends_aligned _ _ _ _ _ Heap b r I).
    + intros. reflexivity.
  - intros x Inside. apply Change. intro Range. apply Inside. intros b r Found.
    destruct (only _ _ Found) as [-> ->]. split; [|intros [Bad _]; contradiction].
    change (98304 <= x < 131400 \/ 144 <= x < 152 \/ 256 <= x < 768) in Range. right. change (80 <= x). lia.
Qed.

(** The second cache word completes the pair. Every legal choice of
    the new retained set must include the payload at address 64. *)
Lemma publish : cache_effect w start end_name ArenaEntry.s state.
Proof.
  intros K m ro arrays Eq _ Cold Old Apart Rules. change (m = memory) in Eq. subst m.
  set (next := fun b => if oid_eqb b (global_id 64) then false else ro b).
  exists (SelectFootprint.plain (fun _ => True)),next,(fun _ => 0). split.
  - intros b Keep. split; [exact I|]. unfold next. destruct (oid_eqb b (global_id 64)) eqn:E; [apply oid_eqb_eq in E; subst b|reflexivity].
    exact (readonly_flag _ _ _ _ (headers_on _ _ _ _ _ (Old state eq_refl ltac:(intros x _; split; reflexivity)) (global_id 64) obj Keep eq_refl)).
  - split; [exact (proj1 (proj2 (proj2 (proj2 Rules))))|]. split.
    + intros n g flag Entry. destruct (published_entry _ _ _ Entry) as (-> & -> & ->).
      split; [reflexivity|]. split; [reflexivity|]. intros _ _. repeat split. exists obj. easy.
    + split; [intros b r Found Life; destruct (only _ _ Found) as [_ ->]; discriminate|].
      split.
      { split; [intros lw b flag|split; [intros lw n|split; [intros lw n|split; [intros k i Bad|intros x (k & i & Bad & _)]; contradiction]]];
          intros (b' & r & a & _ & _ & _ & Bad & _); contradiction. }
      split; [apply storage; reflexivity|]. split.
      * intros x Word b r _ Found. destruct (only _ _ Found) as [-> ->].
        split; [|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; contradiction].
        change (x < 48 \/ 80 <= x). destruct Word as [R|Meta|Frame|n g flag Entry R|g Bad|u d r a lw C D G P Bad].
        -- change (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768) in R. lia.
        -- destruct Meta as [R|[(o & info & [k Bad] & _)|[(n & b & Bad & _)|(? & Bad & _)]]]; [change (2048 <= x < 2064) in R; lia|contradiction|discriminate|contradiction].
        -- destruct Frame as (p & o & _ & High & [[Range|(i & [Lo _] & Range)]|(q & Aux & Range)]);
             change (131408 <= p) in High; try lia.
           pose proof (storage_floor _ 131408 p o q 131408 (Z.le_refl _) ltac:(lia) Aux). lia.
        -- destruct (published_entry _ _ _ Entry) as (_ & -> & _). change (16 <= x < 32) in R. lia.
        -- contradiction.
        -- contradiction.
      * split; [|intros b r _ Found; destruct (only _ _ Found) as [_ ->]; discriminate].
        intros _ x X. split; [intros (k & i & Bad & _); contradiction|].
        intros b r _ Found. destruct (only _ _ Found) as [-> ->].
        split; [|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)]; contradiction].
        change (131472 <= x < 131480) in X. right. change (80 <= x). lia.
Qed.

Example growth : registration slot w start (SelectFootprint.plain (fun _ => False)) (fun _ => false) /\
  frame_unchanged slot ArenaEntry.s state /\ word_at ArenaEntry.s 16 = 0 /\
  exists (K : SelectFootprint.tracked) ro arrays, K (global_id 64) /\ cache_state w K memory ro state /\ separated slot K memory arrays state.
Proof.
  split.
  - split.
    + intros x X. change (131472 <= x < 131480) in X. split.
      * change (~ (98304 <= x < 131408 + 8*0 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
      * intros n g flag Entry. destruct (published_entry _ _ _ Entry) as (_ & -> & _). right. change (32 <= x). lia.
    + split; [intros p cap [-> ->]; split; [intros x X; exact X|split; [reflexivity|intro Bad; elim Bad; reflexivity]]|].
      split; [intros x _; split; [intros (k & i & Bad & _)|intros b r Bad]; contradiction|].
      split; [|split; [intros i Bad|split; [intros k i Bad|split; intros b Bad]]; contradiction].
      intros p cap [-> ->]. left. left. split; [constructor|now left].
  - split.
    + intros x X. change (131472 <= x < 131480) in X. split; [|reflexivity].
      cbn [state set_bytes bytes]. destruct (Z.eqb_spec x 16), (Z.eqb_spec x 24); try lia. reflexivity.
    + split; [reflexivity|].
      destruct (publish (SelectFootprint.plain (fun _ => False)) memory (fun _ => false) (fun _ => 0) eq_refl eq_refl)
        as (K & ro & arrays & _ & _ & HitState & _ & _ & _ & _ & Space & _).
      * intros n g flag Entry. destruct (published_entry _ _ _ Entry) as (_ & -> & _).
        split; [reflexivity|]. split; [reflexivity|]. intros Bad. elim Bad. reflexivity.
      * intros t _ _. constructor; intros; contradiction.
      * intros x _ b r Bad. contradiction.
      * split; [intros lw b flag|split; [intros lw n|split; [intros lw n|split; [intros k i Bad|intros x (k & i & Bad & _)]; contradiction]]];
          intros (d & r & a & Bad & _); contradiction.
      * exists K,ro,arrays. split; [|split; [exact HitState|apply Space; intros x _; split; [intros (k & i & Bad & _)|intros b r Bad]; contradiction]].
        destruct (HitState key (Cache 16 64) false eq_refl) as (_ & _ & Hit).
        exact (proj1 (proj2 (proj2 (Hit ltac:(discriminate) ltac:(discriminate))))).
Qed.
