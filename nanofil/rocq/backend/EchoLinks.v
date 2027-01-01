(** Each function object supplies the addresses and signature that its
    callers inspect. The runtime must return the same object whenever a
    [[getter]] looks up an imported name. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
  ImageViews Amd64AuditTransfer Amd64AuditRegisters.
From Backend Require ImageEnvironment ImageGraft.
From Backend Require Import EchoFiles.
Import ListNotations.
Definition W D := active_world V root D.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma word v m a : history v m -> 1024 <= a <= 81904-8 -> accessible S64 a v = true /\ word_at v a = word_at s a.
Proof.
  intros [_ H] R. split.
  - apply all_mapped_spec. intros k K. change (0 <= k < 8) in K. apply H. unfold fixed. lia.
  - apply read_at_agree. intros k K. change (0 <= k < 8) in K. apply H. unfold fixed. lia.
Qed.
Ltac lower_cases n b Row :=
  change (EchoFiles.lower n = Some b) in Row; unfold EchoFiles.lower in Row;
  repeat match type of Row with context [if ?k then _ else _] => destruct k eqn:? end; try discriminate;
  match goal with H : name_eqb n _ = true |- _ => apply term_eqb_eq in H; subst n end; injection Row as <-.
Ltac fast_cases n tag entry Row :=
  change (EchoFiles.fast n = Some (tag,entry)) in Row; unfold EchoFiles.fast in Row;
  repeat match type of Row with context [if ?k then _ else _] => destruct k eqn:? end; try discriminate;
  match goal with H : name_eqb n _ = true |- _ => apply term_eqb_eq in H; subst n end; injection Row as <- <-.
Section Reply.
Variable count : option Z.
Local Abbreviation rt := (EchoFiles.rt count).
Lemma functions D i : forall n b, function_lower (W D) n = Some b ->
    symbol_address (rt i) (function_object_symbol (name_text n)) = Some (b-16) /\
    forall v m, represents_memory (W D) v m -> function_header v b.
Proof.
  intros n b Row. split; [lower_cases n b Row; reflexivity|]. intros v m H.
  assert (R : 4096 <= b <= 66320) by (lower_cases n b Row; unfold leafbase; lia).
  destruct (word v m (b-16) H ltac:(lia)) as [M E],(word v m (b-8) H ltac:(lia)) as [N F].
  unfold function_header. unfold word_at in E,F. rewrite E,F,M,N. lower_cases n b Row; repeat split; try reflexivity; unfold leafbase; lia.
Qed.
Lemma fast_links D i : forall n tag entry, fast_object (W D) n = Some (tag,entry) -> exists b generic,
    function_lower (W D) n = Some b /\ symbol_address (rt i) (impl_symbol tag (name_text n)) = Some entry /\
    b+24 <= size_modulus S64 /\ forall v m, represents_memory (W D) v m ->
      accessible S64 b v = true /\ word_at v b = entry /\
      accessible S64 (b+16) v = true /\ word_at v (b+16) = tag /\
      accessible S64 (b+8) v = true /\ word_at v (b+8) = generic.
Proof.
  intros n tag entry Row. assert (Obj : exists b, function_lower (W D) n = Some b /\ 4096 <= b <= 66320) by
    (fast_cases n tag entry Row; exists 5120; split; first [reflexivity|lia]).
  destruct Obj as (b & B & R). exists b,(word_at s (b+8)). split; [exact B|]. split; [fast_cases n tag entry Row; reflexivity|].
  split; [change (b+24 <= 2^64); lia|]. intros v m H.
  destruct (word v m b H ltac:(lia)) as [M E],(word v m (b+16) H ltac:(lia)) as [N F].
  rewrite M,E,N,F. split; [reflexivity|]. split; [|split; [reflexivity|split; [|apply (word v m _ H); lia]]];
    fast_cases n tag entry Row; vm_compute in B; injection B as <-; vm_compute; reflexivity.
Qed.
Lemma getters D i n b v m : imported (W D) n = true -> function_lower (W D) n = Some b ->
    represents_memory (W D) v m -> stack v mod 16 = 0 -> 8 <= stack v ->
    accessible S64 (stack v-8) v = true -> exists t,
      call_helper (rt i) (getter_symbol (name_text n)) v = Some t /\ mapped t = mapped v /\
      (forall x, ~ (limit v - stack_slack <= x < stack v) -> bytes t x = bytes v x) /\
      kept_regs v t caller_saved /\ reg64_at t RAX = b /\ reg64_at t RDX = b.
Proof.
  intros _ B H _ _ _. pose proof (proj2 (functions D i n b B) v m H) as (Range & _ & _ & _ & _ & Tag).
  exists (ImageEnvironment.pair_result b v). split.
  - change (word_at v (b-8) = b+131*2^48) in Tag. lower_cases n b B;
      match goal with Tag : word_at v (?p-8) = _ |- _ =>
      change ((if word_at v (p-8) =? p+131*2^48 then Some (ImageEnvironment.pair_result p v) else None) = Some (ImageEnvironment.pair_result p v)); now rewrite Tag,Z.eqb_refl end.
  - split; [reflexivity|]. split; [reflexivity|]. split; [|apply ImageGraft.pair_regs; lia].
    intros r Not. unfold ImageEnvironment.pair_result. rewrite !get_set_reg_other; try reflexivity; intro E; subst r; apply Not; cbn; auto.
Qed.
End Reply.
Lemma meta D x : metadata (W D) x -> 1024 <= x < 81904.
Proof.
  intros [Free|[(o & info & (k & E) & Range)|[(n & b & Row & R)|(b & Bad & _)]]]; [change (2048 <= x < 2064) in Free; lia| | |contradiction].
  - change (In (k,o,info) origins) in E. repeat destruct E as [E|E]; try contradiction; injection E as A B C; subst; lia.
  - change (EchoFiles.lower n = Some b) in Row. unfold EchoFiles.lower in Row. unfold function_bytes in R.
    repeat match type of Row with context [if ?k then _ else _] => destruct k end; try discriminate; injection Row as <-; unfold leafbase in R; lia.
Qed.
