(** The slow path asks the runtime to start initialization. The owner
    runs any constant relocations before publishing the cache. If a
    helper stops the machine, we check the reason for the stop. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Dominance.
From Backend Require Plan Regs.
From Backend Require Import SelectFootprint Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode Amd64File Amd64Checks
  Amd64NativeHeap Amd64GetterLayout Amd64GetterCache Amd64GetterCold Located Gimso SelectTerms SelectRep SelectFile
  SelectDriver SelectRuntime SelectRetained SelectPoll SelectGetter SelectHelper SelectStack
  Amd64AuditTransfer Amd64AuditRegisters SelectReturn SelectMapKeep SelectAuxGetter.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
From Stdlib Require Fin.
From Backend Require Import SelectCold SelectCrossEdge ImageViews FunctionImage FileCuts ImageCold.
From Backend Require Import ColdPath ColdViews ColdSteps.
From Backend Require ImageOrigin ColdOrigin.
Section Cold.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable D : footprint.
Variable i : id.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let s := call_machine c.
Variable j : id.
Let B := files j.
Let W := active_world V j D.
Variable p : nat.
Variable u : machine.
Variable receive : machine -> Prop.
Variable names : list string.
Variable q : nat.
Local Open Scope Z_scope.
Local Abbreviation run := (path files locate relocate V D i c j p u receive names).
Local Abbreviation at_pc := (here files locate relocate i c j p u q).
Local Abbreviation go := (forward files locate relocate V D i c j p u receive names q).
Local Ltac row k := let E := fresh in let P := match goal with P : placed_at _ _ _ |- _ => P end in
  pose proof (P k _ eq_refl) as E; rewrite ?Nat.add_succ_r, ?Nat.add_0_r in E; exact E.

Lemma initialize d pc v l K ro arrays n g flag rs :
  let batch := relocations_call rs (local_object d) (table_name d) in
  let last := (pc+3+List.length batch)%nat in
  ColdOrigin.preservation_and_separation w (program A) c -> honest W (rt B) -> compiles_to_amd64 (program B) (code B) ->
  permissions files locate relocate V D i c names j q p u ->
  In begin_name names -> In end_name names ->
  (rs <> [] -> In relocator names /\ exists a, symbol_address (rt B) (table_name d) = Some a) ->
  immediate_fits S32 (Zlength rs) = true -> symbol_address (rt B) (local_object d) = Some (payload_base g-16) ->
  placed_at (code B) pc (firstn 3 (skipn 5 (slow_lines d))) ->
  placed_at (code B) (pc+3)%nat batch -> placed_at (code B) last (skipn 8 (slow_lines d)) -> at_pc pc v ->
  8 <= stack v -> limit s - 32 <= stack v <= stack s -> stack v mod 16 = 0 -> reg64_at v RBX = tls s ->
  reg64_at v RSI = reg64_at u RSI -> data_cache w n = Some (g,flag) -> data_cache W n = Some (g,flag) ->
  begin_pair v = g -> miss v g -> retained_on w (program A) c l v K ro arrays -> entry_roots w c l K v ->
  top v <> 0 ->
  (forall y K' ro' arr, at_pc (last+3)%nat y -> intact w c v y ->
    word_at y (top v+8) = passed v -> lock_state w (bytes y) (tls s) = released -> published y g ->
    growth (lc_mem l) K K' ro ro' -> retained_on w (program A) c l y K' ro' arr ->
    K' (global_id (payload_base g)) -> ro' (global_id (payload_base g)) = flag ->
    run (last+3)%nat y) -> run pc v.
Proof.
  intros batch last Ready H Comp Sites Start Finish Table Fits Object Here Batch EndRows Reach Low Range Align BX RSI Entry Provider Pair Cold Ret
    (Thread & Free & Frame & High & Bounds & Prefix & Support & Roots) NZ Next.
  fold s in Thread, Free.
  assert (Carry : forall z, intact w c v z -> helper_prefix c z).
  { intros z U. eapply copy_prefix; [exact Prefix|exact Thread|now rewrite (intact_sp _ _ _ _ U)|exact (intact_top _ _ _ _ U)|].
    intros a o Link. exact (proj1 (intact_links _ _ _ _ U _ Bounds _ _ Link)). }
  assert (End : forall t K0 ro0 arr0, at_pc last t -> intact w c v t ->
    word_at t (top v+8) = passed v -> SelectRuntime.active (lock_state w (bytes t) (tls s)) = [g] ->
    growth (lc_mem l) K K0 ro ro0 -> retained_on w (program A) c l t K0 ro0 arr0 -> run last t).
  { clear Here Batch. intros t K0 ro0 arr0 At Keep Saved Held Grow State.
    eapply go; [exact At|row 0%nat|reflexivity|discriminate|reflexivity|discriminate|].
    intro h3. set (x := pass_thread t). exists (S last),x. split; [reflexivity|]. intro R4.
    assert (U : intact w c v x).
    { eapply intact_prepare; [exact Keep|reflexivity|reflexivity|]. intros r Safe. unfold x,pass_thread.
      rewrite get_set_reg_other; [reflexivity|intro E; subst; apply Safe; simpl; auto 7]. }
    assert (T : reg64_at x RDI = tls s).
    { unfold x. rewrite restore_thread, <- BX. apply (intact_regs _ _ _ _ Keep). simpl. intuition discriminate. }
    assert (Head : top x = top v) by (unfold top at 1; rewrite T; exact (intact_top _ _ _ _ U)).
    assert (After : retained_on w (program A) c l x K0 ro0 arr0).
    { eapply retained_change_by; [exact (proj1 Ready)|exact State|reflexivity|]. intros a _. split; reflexivity. }
    assert (SP := intact_sp _ _ _ _ U).
    eapply (invoke_helper files locate relocate V D i c j p u receive names q _ x end_name _ ltac:(now rewrite SP) H Comp Sites R4);
      [row 1%nat|exact Finish|simpl; auto|now rewrite SP|now rewrite SP|exact T|discriminate|exact (history_at _ _ _ _ _ _ _ _ After)|exact (locks_at _ _ _ _ _ _ _ _ After)| |].
    { intros _. rewrite T. split.
      - change (SelectRuntime.active (lock_state w (bytes t) (tls s)) <> []). rewrite Held. discriminate.
      - split; [exact (caches_at _ _ _ _ _ _ _ _ After)|]. unfold reg64_at.
        rewrite (intact_regs _ _ _ _ U RBP) by (simpl; intuition discriminate). exact (proj2 High). }
    intros y Valid' Loan' Physical' Call' Storage' R5.
    assert (Slot : stack_word x 0 None (top x+8)).
    { rewrite Head. change (stack x + 0 <= top v + 8 /\ top v + 8 + 8 <= reg64_at x RBP + 16 /\ True).
      unfold reg64_at. rewrite (intact_regs _ _ _ _ U RBP) by (simpl; intuition discriminate). unfold reg64_at in High. intuition lia. }
    assert (Act : SelectRuntime.active (lock_state w (bytes x) (reg64_at x RDI)) = [g]) by (rewrite T; exact Held).
    destruct (ColdViews.end_return files V D i c j Ready H _ _ _ _ _ _ _ _ _ (Carry x U) Valid' Loan' Physical' Call' After Entry Provider Act Slot)
      as (Conv' & Origin & Release & Hit & K' & ro' & arr & More & Final & Kept & Flag).
    rewrite T in Release. rewrite Head in Origin. change (word_at y (top v+8) = word_at t (top v+8)) in Origin. rewrite Saved in Origin.
    assert (Label : nth_error (code B) (S (S last)) = Some (label (local_done d))) by (row 2%nat).
    eapply label_path; [exact Label|]. rewrite !Nat.add_succ_r,Nat.add_0_r in Next.
    eapply Next; [| |exact Origin|exact Release|exact Hit| |exact Final|exact Kept|exact Flag].
    - destruct R5 as (log & Depth & Reach'). exists log. split; [exact Depth|]. eapply FunctionImage.skip; eassumption.
    - eapply intact_helper with (name:=end_name); [exact U|exact T| |auto| |exact Conv'].
      + change (agree w v (word_at t (top v+8)) (word_at v (top v+8))). rewrite Saved. exact (proj1 Support).
      + exact (storage V D i c j _ _ _ (or_intror (or_introl eq_refl)) Storage').
    - split.
      + intros b InK. destruct (proj1 Grow b InK) as [New Eq]. rewrite <- Eq. now apply (proj1 More).
      + destruct More as (_ & GH & GF & GS). destruct Grow as (_ & MH & MF & MS).
        split; [intros; apply GH; now apply MH|]. split.
        * intros b obj Found Life. now rewrite (GF _ _ Found Life), (MF _ _ Found Life).
        * intros b obj New Found Kind. apply (MS b obj); try assumption. exact (GS b obj New Found Kind). }
  clear EndRows.
  eapply (invoke_helper files locate relocate V D i c j p u receive names q pc v begin_name _ Low H Comp Sites Reach);
    [clear Batch; row 0%nat|exact Start|now left|exact Range|exact Align|exact Thread|auto|exact (history_at _ _ _ _ _ _ _ _ Ret)|exact (locks_at _ _ _ _ _ _ _ _ Ret)|discriminate|].
  intros t Valid Loan Physical Call Storage R1.
  destruct (ColdViews.begin_return files V D i c j Ready H _ _ _ _ _ _ Prefix Valid Loan Physical Call Ret Roots NZ) as (Conv & Saved & State).
  rewrite <- Thread in Free. destruct (first_owner _ _ _ _ _ _ _ _ H Valid Storage Call Provider Pair Cold Free) as [Own Held].
  rewrite Thread in Held. change (lock_state w (bytes t) (tls s) = Generation [g] [g]) in Held.
  assert (Keep : intact w c v t).
  { eapply intact_helper; [|exact Thread|now left|now left|exact (storage V D i c j _ _ _ (or_introl eq_refl) Storage)|exact Conv].
    constructor; [intros r _; reflexivity|unfold top; now rewrite Thread|reflexivity|unfold links_kept; auto|intros; reflexivity|intros; reflexivity|intros; now split|unfold rows_kept,row_storage; repeat split|unfold arrays_kept; repeat split]. }
  eapply go; [exact R1|clear Batch; row 1%nat|reflexivity|discriminate|reflexivity|discriminate|].
  intro h. exists (S (S pc)),(init_test h t). split; [reflexivity|]. intro R2.
  eapply go; [exact R2|clear Batch; row 2%nat|reflexivity|discriminate|reflexivity|discriminate|].
  intro h2. exists (S (S (S pc))),(init_test h t). split.
  { unfold file_step. cbn [local_call helper_form is_ret extra_decode].
    change (Ins "jz" None [sym (local_done d)]) with (ins0 "jz" [sym (local_done d)]).
    rewrite initialization_branch,Own. reflexivity. }
  intro R3. replace (S (S (S pc))) with (pc+3)%nat in R3 |- * by lia.
  assert (Flags : intact w c v (init_test h t)).
  { eapply intact_prepare; [exact Keep|reflexivity|reflexivity|]. intros r _. unfold init_test. now rewrite get_reg_set_flags. }
  unfold last,batch in End. destruct rs as [|r rs].
  - cbn [relocations_call List.length] in End. rewrite Nat.add_0_r in End.
    eapply End with (K0:=K) (ro0:=ro) (arr0:=arrays); [exact R3|exact Flags|exact Saved|exact (f_equal SelectRuntime.active Held)|split; auto|].
    eapply retained_change_by; [exact (proj1 Ready)|exact State|reflexivity|]. intros a _. split; reflexivity.
  - destruct (Table ltac:(discriminate)) as (Member & a & Link).
    eapply (arguments files locate relocate V D i c j p u receive names q d _ _ _ _ r rs R3 Batch Object Link Fits).
    intros At Line. set (x := batch_args _ _ _ _) in At |- *.
    assert (U : intact w c v x).
    { eapply intact_prepare; [exact Flags|reflexivity|reflexivity|]. intros z Safe.
      unfold x,batch_args,pass_thread. now rewrite !get_set_reg_other by (intro E; subst; apply Safe; simpl; auto 7). }
    assert (T : reg64_at x RDI = tls s).
    { change (reg64_at (pass_thread (init_test h t)) RDI = tls s). rewrite restore_thread, <- BX.
      apply (intact_regs _ _ _ _ Flags). simpl. intuition discriminate. }
    assert (SP := intact_sp _ _ _ _ U).
    assert (After : retained_on w (program A) c l x K ro arrays).
    { eapply retained_change_by; [exact (proj1 Ready)|exact State|reflexivity|]. intros b _. split; reflexivity. }
    eapply (invoke_helper files locate relocate V D i c j p u receive names q _ x relocator _ ltac:(now rewrite SP) H Comp Sites At);
      [exact Line|exact Member|simpl; auto|now rewrite SP|now rewrite SP|exact T|discriminate|exact (history_at _ _ _ _ _ _ _ _ After)|exact (locks_at _ _ _ _ _ _ _ _ After)|discriminate|].
    intros y Valid' Loan' Physical' Call' Storage' R4.
    assert (Head : top x = top v) by (unfold top at 1; rewrite T; exact (intact_top _ _ _ _ U)).
    assert (Origin : word_at x (top x+8) = passed v) by (rewrite Head; exact Saved).
    pose proof (begin_roots w c v t x K (lc_mem l) (storage V D i c j _ _ _ (or_introl eq_refl) Storage)
      Thread Bounds eq_refl eq_refl Head Origin Support Roots) as Traced.
    destruct (ColdViews.batch_return files V D i c j Ready H _ _ _ _ _ _ (Carry x U) Valid' Loan' Physical' Call' After Traced)
      as (Preserve & Word & Active & K' & ro' & arr & More & Final).
    rewrite Origin,Head in Word. rewrite T in Active. change (bytes x) with (bytes t) in Active. fold w in Active. rewrite Held in Active.
    cbn [relocations_call List.length] in End. replace (S (pc+3+4)) with (pc+3+5)%nat in R4 |- * by lia.
    eapply End; [exact R4| |exact Word|exact Active|exact More|exact Final].
    eapply intact_helper with (name:=relocator); [exact U|exact T| |auto| |exact Preserve].
    + change (agree w v (word_at t (top v+8)) (word_at v (top v+8))). rewrite Saved. exact (proj1 Support).
    + exact (storage V D i c j _ _ _ (or_intror (or_intror (or_introl eq_refl))) Storage').
Qed.
End Cold.
