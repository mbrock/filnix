(** The slow path asks the runtime to start initialization. Only the
    owner calls the end helper. If either helper stops the machine,
    the proof checks the reason instead of assuming a return. *)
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
Variable q : nat.
Local Open Scope Z_scope.
Local Abbreviation run := (path files locate relocate V D i c j p u receive).
Local Abbreviation at_pc := (here files locate relocate i c j p u q).
Local Abbreviation go := (forward files locate relocate V D i c j p u receive q).
Local Ltac row k := let E := fresh in let P := match goal with P : placed_at _ _ _ |- _ => P end in
  pose proof (P k _ eq_refl) as E; rewrite ?Nat.add_succ_r, ?Nat.add_0_r in E; exact E.

Lemma initialize d pc v l K ro arrays n g flag :
  ColdOrigin.preservation_and_separation w (program A) c -> honest W (rt B) -> compiles_to_amd64 (program B) (code B) ->
  provider_sites files locate relocate W i c j q p u ->
  placed_at (code B) pc (skipn 5 (slow_lines d)) -> at_pc pc v ->
  8 <= stack v -> limit s - 32 <= stack v <= stack s -> stack v mod 16 = 0 -> reg64_at v RBX = tls s ->
  reg64_at v RSI = reg64_at u RSI -> data_cache w n = Some (g,flag) -> data_cache W n = Some (g,flag) ->
  begin_pair v = g -> miss v g -> retained_on w (program A) c l v K ro arrays -> entry_roots w c l K v ->
  top v <> 0 ->
  (forall y K' ro' arr, at_pc (pc+6)%nat y -> intact w c v y ->
    word_at y (top v+8) = passed v -> lock_state w (bytes y) (tls s) = released -> published y g ->
    growth (lc_mem l) K K' ro ro' -> retained_on w (program A) c l y K' ro' arr ->
    K' (global_id (payload_base g)) -> ro' (global_id (payload_base g)) = flag ->
    run (pc+6)%nat y) -> run pc v.
Proof.
  intros Ready H Comp Sites Here Reach Low Range Align BX RSI Entry Provider Pair Cold Ret
    (Thread & Free & Frame & High & Bounds & Prefix & Support & Roots) NZ Next.
  fold s in Thread, Free.
  eapply (invoke_helper files locate relocate V D i c j p u receive q pc v begin_name _ Low H Comp Sites Reach);
    [row 0%nat|now left|exact Range|exact Align|exact Thread|auto|exact (history_at _ _ _ _ _ _ _ _ Ret)|exact (locks_at _ _ _ _ _ _ _ _ Ret)|].
  intros t Valid Loan Physical Call Storage R1.
  destruct (ColdViews.begin_return files V D i c j Ready H _ _ _ _ _ _ Prefix Valid Loan Physical Call Ret Roots NZ) as (Conv & Saved & State).
  rewrite <- Thread in Free. destruct (first_owner _ _ _ _ _ _ _ _ H Valid Storage Call Provider Pair Cold Free) as [Own Held].
  rewrite Thread in Held.
  assert (Keep : intact w c v t).
  { eapply intact_helper; [|exact Thread|now left|now left|exact (storage V D i c j _ _ _ (or_introl eq_refl) Storage)|exact Conv].
    constructor; [intros r _; reflexivity|unfold top; now rewrite Thread|reflexivity|unfold links_kept; auto|intros; reflexivity|intros; reflexivity|intros; now split|unfold rows_kept,row_storage; repeat split|unfold arrays_kept; repeat split]. }
  eapply go; [exact R1|row 1%nat|reflexivity|discriminate|reflexivity|discriminate|].
  intro h. exists (S (S pc)),(init_test h t). split; [reflexivity|]. intro R2.
  eapply go; [exact R2|row 2%nat|reflexivity|discriminate|reflexivity|discriminate|].
  intro h2. exists (S (S (S pc))),(init_test h t). split.
  { unfold file_step. cbn [local_call helper_form is_ret extra_decode].
    change (Ins "jz" None [sym (local_done d)]) with (ins0 "jz" [sym (local_done d)]).
    rewrite initialization_branch,Own. reflexivity. }
  intro R3. eapply go; [exact R3|row 3%nat|reflexivity|discriminate|reflexivity|discriminate|].
  intro h3. set (x := pass_thread (init_test h t)). exists (S (S (S (S pc)))),x. split; [reflexivity|]. intro R4.
  assert (U : intact w c v x).
  { eapply intact_prepare; [exact Keep|reflexivity|reflexivity|]. intros r Safe. unfold x,pass_thread,init_test.
    rewrite get_set_reg_other by (intro E; subst; apply Safe; simpl; auto 7). now rewrite get_reg_set_flags. }
  assert (T : reg64_at x RDI = tls s).
  { unfold x. rewrite restore_thread. unfold init_test,reg64_at. rewrite get_reg_set_flags.
    rewrite (intact_regs _ _ _ _ Keep RBX) by (simpl; intuition discriminate). exact BX. }
  assert (Head : top x = top v) by (unfold top at 1; rewrite T; exact (intact_top _ _ _ _ U)).
  assert (After : retained_on w (program A) c l x K ro arrays).
  { eapply retained_change_by; [exact (proj1 Ready)|exact State|reflexivity|]. intros a _. split; reflexivity. }
  assert (SP := intact_sp _ _ _ _ U).
  eapply (invoke_helper files locate relocate V D i c j p u receive q _ x end_name _ ltac:(now rewrite SP) H Comp Sites R4);
    [row 4%nat|right; now left|now rewrite SP|now rewrite SP|exact T|discriminate|exact (history_at _ _ _ _ _ _ _ _ After)|exact (locks_at _ _ _ _ _ _ _ _ After)|].
  intros y Valid' Loan' Physical' Call' Storage' R5.
  assert (Carry : helper_prefix c x).
  { eapply copy_prefix; [exact Prefix|exact Thread|lia|exact (intact_top _ _ _ _ U)|].
    intros a o Link. exact (proj1 (intact_links _ _ _ _ U _ Bounds _ _ Link)). }
  assert (Slot : stack_word x 0 None (top x+8)).
  { rewrite Head. change (stack x + 0 <= top v + 8 /\ top v + 8 + 8 <= reg64_at x RBP + 16 /\ True).
    unfold reg64_at. rewrite (intact_regs _ _ _ _ U RBP) by (simpl; intuition discriminate). unfold reg64_at in High. intuition lia. }
  assert (Act : SelectRuntime.active (lock_state w (bytes x) (reg64_at x RDI)) = [g]).
  { rewrite T. exact (f_equal SelectRuntime.active Held). }
  destruct (ColdViews.end_return files V D i c j Ready H _ _ _ _ _ _ _ _ _ Carry Valid' Loan' Physical' Call' After Entry Provider Act Slot)
    as (Conv' & Origin & Release & Hit & K' & ro' & arr & More & Final & Kept & Flag).
  rewrite T in Release. rewrite Head in Origin. change (word_at y (top v+8) = word_at t (top v+8)) in Origin. rewrite Saved in Origin.
  assert (Label : nth_error (code B) (S (S (S (S (S pc))))) = Some (label (local_done d))) by (row 5%nat).
  eapply label_path; [exact Label|]. rewrite !Nat.add_succ_r,Nat.add_0_r in Next.
  eapply Next; [| |exact Origin|exact Release|exact Hit|exact More|exact Final|exact Kept|exact Flag].
  - destruct R5 as (log & Depth & Reach'). exists log. split; [exact Depth|]. eapply FunctionImage.skip; eassumption.
  - eapply intact_helper with (name:=end_name); [exact U|exact T| |auto| |exact Conv'].
    + change (agree w v (word_at t (top v+8)) (word_at v (top v+8))). rewrite Saved. exact (proj1 Support).
    + exact (storage V D i c j _ _ _ (or_intror (or_introl eq_refl)) Storage').
Qed.
End Cold.
