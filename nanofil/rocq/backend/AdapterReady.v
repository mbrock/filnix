(** The caller wants to keep one byte of its stack safe during the call.
    We put that byte just above the return address, where the first
    stack argument would normally go. Here the caller passes all four
    pointers in a buffer, so the byte still belongs to the caller. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Step
  Amd64Flow Amd64File Amd64Procedure Amd64ProcedureLoop Amd64Compiled Amd64Checks Gimso SelectTerms SelectRuntime SelectRep
  SelectFootprint SelectCall SelectGetterExample SelectImportedExample ViewFiles ViewHonest ViewReady LockHeap LockPublish LockReady AdapterFiles.
From Backend Require PacketFirst PacketRoot PacketFacts ImageOrigin PlainHandles.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition args := repeat (Arg P (Tmp (TAtom "p"))) 4.
Lemma initial_input : represented true input memory.
Proof.
  split; [|vm_compute; easy]. apply (move cold input memory initial); [reflexivity|].
  intros x R. change (data x = bytes cold x). unfold data. destruct (Z.ltb_spec x 128); [reflexivity|lia].
Qed.
Lemma first_cache : cache_state (world_at src) none memory (fun _ => false) input.
Proof.
  intros n g flag E. change (data_cache (w src) n = Some (g,flag)) in E.
  destruct (keys _ _ _ E) as [->|[->|[->| ->]]]; vm_compute in E; injection E as <- <-;
    (split; [reflexivity|split; [reflexivity|intros Bad; exfalso; apply Bad; reflexivity]]).
Qed.
Lemma outside x : ~ (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768) -> ~ PacketRoot.lent origin x.
Proof. exact (fun H => H). Qed.
Lemma copied n : copies_global AdapterFiles.caller n -> n = key.
Proof.
  intros (f & b & d & [E|[]] & B & Inst). injection E as <-. destruct B as [<-|[]].
  destruct Inst as [Bad|[Eq|[]]]; [discriminate|injection Eq as _ <-; reflexivity].
Qed.
Lemma stable_input v t : private_change input v t -> function_header v 40976 -> function_header t 40976.
Proof.
  intros Change Header. apply (fixed_header v t Header). intros a A.
  assert (Same : forall x, 40960 <= x < 40976 -> bytes t x = bytes v x /\ mapped t x = mapped v x).
  { intros x X. apply Change. change (~ (98304 <= x < 131400 \/ 144 <= x < 152 \/ 256 <= x < 768)). lia. }
  split.
  - apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same. lia.
  - unfold accessible. apply Bool.eq_true_iff_eq. rewrite !all_mapped_spec.
    split; intros H i I; specialize (H i I); change (0 <= i < 8) in I;
      pose proof (proj2 (Same (a+i) ltac:(lia))); congruence.
Qed.

Theorem admitted : PacketRoot.Generic.ready (world_at src) AdapterFiles.caller origin.
Proof.
  constructor.
  - split; [now left|]. split; [reflexivity|]. split; [reflexivity|]. split; [right; right; right; now left|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [intros f spec [Eq|[]] Spec; injection Eq as <-; vm_compute in Spec; injection Spec as <-; vm_compute; easy|].
    split; [vm_compute; reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; easy|].
    exists args. eexists. eexists. exists none,(fun _ => false).
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    split; [vm_compute; easy|]. split; [vm_compute; easy|].
    split; [split; [vm_compute; easy|split; [left; vm_compute; easy|intros; reflexivity]]|].
    split; [intros t _ _; constructor; intros; contradiction|]. split; [intros; contradiction|].
    split; [apply PlainHandles.empty_callers; reflexivity|]. split.
    + apply PacketFacts.cells_from_packet.
      * split; [vm_compute; lia|]. split; [reflexivity|]. do 4 (constructor; [right; right; now left|]). constructor.
      * reflexivity.
      * do 4 (split; [exists 0,0; split; [vm_compute; easy|split; [reflexivity|apply PacketFirst.zero_lower]]|]). exact I.
    + split; [exact first_cache|]. split.
      * split.
        -- intros f [Eq|[]] which Kind. injection Eq as <-.
           destruct Kind as [<-|[<-|[]]]; eexists; eexists; (split;
             [first [left; reflexivity|right; left; reflexivity]|intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split]).
        -- split; [intros o info (k & E); destruct E as [E|[E|[E|[E|[]]]]]; injection E as A B C; subst; vm_compute; easy|].
           intros x Meta. split; [reflexivity|]. pose proof (metadata_high true src D x Meta).
           change (~ (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
      * split; [apply PlainHandles.empty_shadows|].
        split; [intros x Meta b r Bad; contradiction|]. split.
        { intros x X. change (x = 131408) in X. subst x. split; [apply outside; lia|].
          intros n g flag E. change (data_cache (w src) n = Some (g,flag)) in E.
          destruct (keys _ _ _ E) as [->|[->|[->| ->]]]; vm_compute in E; injection E as <- <-; right; vm_compute; easy. }
        split; [intros p cap Bad; contradiction|]. split; [apply PlainHandles.plain_separated; intros x X b obj Bad; contradiction|].
        split; [intros p cap Bad; contradiction|]. split; [intros i Bad; contradiction|].
        split; [intros k i Bad; contradiction|split; intros b Bad; contradiction].
  - exact initial_input.
  - intros n b x Row [Range|[[entry Bad] _]]; [|discriminate].
    destruct (pin true n b Row) as [_ [_ ->]]. apply outside. lia.
  - exact (initial_bytes _ _ _ LockReady.admitted).
  - exact (initial_regions _ _ _ LockReady.admitted).
  - reflexivity.
  - split; [intros n lk a items l flags [Bad|[]]; discriminate|].
    intros n g flag Row x X. split; [apply outside|change (~ (98304 <= x < 131408 \/ 128 <= x < 152 \/ 256 <= x < 768))];
      change (data_cache (w src) n = Some (g,flag)) in Row; destruct (keys _ _ _ Row) as [->|[->|[->| ->]]];
      vm_compute in Row; injection Row as <- <-; cbn [SelectRuntime.address] in X; lia.
  - intros n [Copy [Bad _]]. apply copied in Copy. subst n. discriminate.
  - intros n g sig [[Copy [Bad _]] _]. apply copied in Copy. subst n. discriminate.
  - intros n [(f & b & d & a & [E|[]] & B & I) _]. injection E as <-. destruct B as [<-|[]]. destruct I as [Bad|[Bad|[]]]; discriminate.
  - intros n [Copy _]. apply copied in Copy. subst n. exists pair,false,obj. repeat split.
  - intros v t m [H Header] Change. destruct (stable input v t m above H Change) as [Next G].
    split; [split; [exact Next|now apply (stable_input v)]|exact G].
  - intros v t m K ro arr b r a z value [H Header] Heap Keep Found Live Lo Hi Map Write.
    destruct (payload_stable _ _ _ LockReady.admitted v t m K ro arr b r a z value H Heap Keep Found Live Lo Hi Map Write) as [Next G].
    split; [split; [exact Next|]|exact G]. destruct H as (_ & _ & R & _). rewrite R in Found.
    destruct (only_object _ _ Found) as [-> ->]. change (a + Z.of_nat (size_bytes z) <= 80) in Hi.
    apply (fixed_header v t Header). intros p P. split; [|unfold accessible; now rewrite Map].
    apply read_at_agree. intros i I. rewrite Write. unfold write_at. rewrite write_bytes_outside by lia. reflexivity.
  - intros v t m K ro arr b r a p lw [H _] Heap Auth Keep Found _ _ NZ.
    pose proof (shape _ _ _ _ _ H Heap) as S. destruct H as (_ & _ & R & _).
    rewrite R in Found. destruct (only_object _ _ Found) as [-> _]. exact (False_rect _ (NZ (proj2 (S Keep)))).
  - apply flat_locals; [reflexivity|intros g [E|[]]; injection E as <-; reflexivity].
  - apply sample_inline; reflexivity.
  - exists (set_reg S64 RSP 131416 input). split; [vm_compute; easy|]. intros x X. change (x = 131408) in X.
    subst x. split; [vm_compute; easy|apply outside; lia].
Qed.
