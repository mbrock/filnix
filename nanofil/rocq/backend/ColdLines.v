(** A [[getter]] reads the two words of a cached pointer separately.
    Either zero word sends the machine to the same initializer. We
    follow both branches in the provider's listing. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Dominance.
From Backend Require Plan Regs.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode Amd64File Amd64Checks
  Amd64NativeHeap Amd64GetterLayout Amd64GetterCache Amd64GetterCold Located Gimso SelectTerms SelectRep SelectFile
  SelectDriver SelectRuntime SelectRetained SelectPoll SelectGetter SelectHelper SelectStack
  Amd64AuditTransfer Amd64AuditRegisters SelectReturn SelectMapKeep SelectAuxGetter.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
From Stdlib Require Fin.
From Backend Require Import SelectCold SelectCrossEdge ImageViews FunctionImage FileCuts ImageCold.
From Backend Require Import ColdPath ColdViews.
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

Lemma load d off dst pc v a :
  let x := if Z.eqb off 0 then rip (local_cache d) else rip_plus (local_cache d) 8 in
  let regname := if Z.eqb off 0 then reg "rax" else reg "rdx" in
  at_pc pc v -> nth_error (code B) pc = Some (ins "mov" "q" [x;regname]) ->
  ((off = 0 /\ dst = RAX) \/ (off = 8 /\ dst = RDX)) ->
  linked_word (rt B) (local_cache d) off = Some a -> accessible S64 a v = true ->
  (exists before after, code B = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
    Label (LSym (local_cache d)) :: Dir (DZero (LInt 16)) :: after)%list) ->
  (forall t, t = set_reg S64 dst (word_at v a) v -> at_pc (S pc) t -> run (S pc) t) -> run pc v.
Proof.
  intros x regname Reach At Kind Link Map (before & after & Defined) Next.
  eapply go with (effect:=Extra (LoadLinked (local_cache d) off dst));
    [exact Reach|exact At|destruct Kind as [[-> ->]|[-> ->]]; reflexivity|discriminate|destruct Kind as [[-> _]|[-> _]]; reflexivity| |].
  - intros ir access (Eq & Size & Rights). right; left; left. split; [exact Rights|]. split; [exact Size|].
    exists (local_symbol d),off,before,after. split; [tauto|now split].
  - intro h. exists (S pc),(set_reg S64 dst (word_at v a) v). split; [|now apply Next].
    transitivity (extra_step (addr B) h pc (LoadLinked (local_cache d) off dst) v);
      [destruct Kind as [[-> ->]|[-> ->]]; reflexivity|].
    cbn [extra_step]. now rewrite Link,Map.
Qed.

Lemma branch pc v h a name k :
  let t := cache_test a v h in
  forall h', label_pc (code B) name = Some k ->
  file_step (addr B) h' pc (ins0 "jz" [sym name]) t = Some (Go (if a =? 0 then k else S pc),t).
Proof.
  intros t h' Target.
  change (option_map (fun z => (Go z,t)) (next_pc (code B) pc (if Z.land a a =? 0 then Some name else None)) =
     Some (Go (if a =? 0 then k else S pc),t)).
  rewrite Z.land_diag. destruct (a =? 0); [|reflexivity].
  change (option_map (fun z => (Go z,t)) (label_pc (code B) name) = Some (Go k,t)). now rewrite Target.
Qed.

Lemma cache d g pc v : let slow := (pc+8)%nat in
  at_pc pc v -> placed_at (code B) pc (warm_lines d) -> label_pc (code B) (local_slow d) = Some slow ->
  linked_word (rt B) (local_cache d) 0 = Some (address g) -> linked_word (rt B) (local_cache d) 8 = Some (address g+8) ->
  accessible S64 (address g) v = true -> accessible S64 (address g+8) v = true -> miss v g ->
  (exists before after, code B = (before ++ Dir (DSection SBss) :: Dir (DP2align (LInt 4)) ::
    Label (LSym (local_cache d)) :: Dir (DZero (LInt 16)) :: after)%list) ->
  (forall t, at_pc slow t -> bytes t = bytes v -> mapped t = mapped v ->
    (forall r, r <> RAX -> r <> RDX -> reg64_at t r = reg64_at v r) -> run slow t) -> run pc v.
Proof.
  intros slow Reach Here Target Left Right A1 A2 Cold Defined Next.
  eapply (load d 0 RAX _ _ _ Reach); [row 0%nat|left; now split|exact Left|exact A1|exact Defined|].
  intros t -> R1. eapply (load d 8 RDX _ _ _ R1); [row 1%nat|right; now split|exact Right|exact A2|exact Defined|].
  intros t -> R2. set (y := set_reg S64 RDX _ _) in R2 |- *.
  assert (X : get_reg S64 RAX y = word_at v (address g)).
  { unfold y. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range. }
  assert (Y : get_reg S64 RDX y = word_at v (address g+8)).
  { unfold y. rewrite get_set_reg_same by reflexivity. apply wrap_small, read_at_range. }
  eapply go; [exact R2|row 2%nat|reflexivity|discriminate|reflexivity|discriminate|].
  intro h. exists (S (S (S pc))),(cache_test (get_reg S64 RAX y) y h). split; [reflexivity|]. intro R3.
  eapply go; [exact R3|row 3%nat|reflexivity|discriminate|reflexivity|discriminate|].
  intro h'. do 2 eexists. split; [exact (branch _ _ _ _ _ _ h' Target)|].
  rewrite X. destruct (Z.eqb_spec (word_at v (address g)) 0) as [Zero|Nonzero].
  - intro At. apply Next; [exact At|reflexivity|reflexivity|].
    intros r P Q. unfold reg64_at, cache_test, y. now rewrite get_reg_set_flags, !get_set_reg_other by assumption.
  - intro R4. set (t := cache_test _ y h) in R4 |- *.
    eapply go; [exact R4|row 4%nat|reflexivity|discriminate|reflexivity|discriminate|].
    intro h2. exists (S (S (S (S (S pc))))),(cache_test (get_reg S64 RDX t) t h2). split; [reflexivity|]. intro R5.
    eapply go; [exact R5|row 5%nat|reflexivity|discriminate|reflexivity|discriminate|].
    intro h3. do 2 eexists. split; [exact (branch _ _ _ _ _ _ h3 Target)|].
    assert (Zero : get_reg S64 RDX t = 0) by (unfold t, cache_test; rewrite get_reg_set_flags, Y; destruct Cold; congruence).
    rewrite Zero. intro At. apply Next; [exact At|reflexivity|reflexivity|].
    intros r P Q. unfold reg64_at, t, cache_test, y. now rewrite !get_reg_set_flags, !get_set_reg_other by assumption.
Qed.
End Cold.
