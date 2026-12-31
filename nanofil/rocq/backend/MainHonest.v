(** Both files rely on the runtime to return the function objects that the linker chose.
    We check the addresses and tags against the object headers in memory,
    even when a caller has borrowed part of the stack. *)

From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Amd64File Amd64Checks Gimso SelectRep SelectRuntime SelectTerms ImageViews SelectCrossEdge FunctionImage SelectImport SelectDriver.
From Backend Require ImageGraft ImageEnvironment DirectBuild ImageExtended DirectManifest NextChoice Ownership DirectGrants BufferedOrigin Joint ResolutionControl.
From Backend Require Import MainFiles MainReplay MainSpace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import MainLinks MainGrants.
From Backend Require Import SelectFootprint Amd64AuditTransfer Amd64AuditRegisters Amd64Poll Amd64Aux.
Local Abbreviation WW := (active_world V root).
Lemma getters D i n b v m : imported (WW D) n = true -> function_lower (WW D) n = Some b ->
    represents_memory (WW D) v m -> stack v mod 16 = 0 -> 8 <= stack v ->
    accessible S64 (stack v-8) v = true -> exists t,
      call_helper (rt (files i)) (getter_symbol (name_text n)) v = Some t /\ mapped t = mapped v /\
      (forall x, ~ (limit v - stack_slack <= x < stack v) -> bytes t x = bytes v x) /\
      kept_regs v t caller_saved /\ reg64_at t RAX = b /\ reg64_at t RDX = b.
Proof.
  intros _ B H _ _ _. pose proof (proj2 (functions D i n b B) v m H) as (Range & _ & _ & _ & _ & Tag).
  exists (ImageEnvironment.pair_result b v). split.
  - change (word_at v (b-8) = b+131*2^48) in Tag. cases n b B;
      match goal with Tag : word_at v (?p-8) = _ |- _ =>
      change ((if word_at v (p-8) =? p+131*2^48 then Some (ImageEnvironment.pair_result p v) else None) = Some (ImageEnvironment.pair_result p v)); now rewrite Tag,Z.eqb_refl end.
  - split; [reflexivity|]. split; [reflexivity|]. split; [|apply ImageGraft.pair_regs; lia].
    intros r Not. unfold ImageEnvironment.pair_result. rewrite !get_set_reg_other; try reflexivity; intro E; subst r; apply Not; cbn; auto.
Qed.
Lemma runtime i D : honest (active_world V i D) (rt (files i)).
Proof.
  constructor; try solve [intros; discriminate | unfold contract; intros v t [_ Bad]; discriminate | unfold contract; intros K v t [_ Bad]; discriminate].
  - intros n which o info E. change (In (Some (n,which),o,info) origins) in E.
    repeat destruct E as [E|E]; try contradiction; inversion E; subst; split; reflexivity.
  - reflexivity.
  - exact (functions D i).
  - intros n tag dest Row. change (fast n = Some (tag,dest)) in Row. unfold fast in Row.
    repeat match type of Row with context [if ?k then _ else _] => destruct k eqn:? end; try discriminate;
      match goal with E : name_eqb n _ = true |- _ => apply term_eqb_eq in E; subst n end; injection Row as <- <-.
    1: exists 17760,(word_at initial (17760+8)). 2: exists 33568,(word_at initial (33568+8)).
    all: split; [reflexivity|]. all: split; [reflexivity|]. all: split; [vm_compute;easy|].
    all: intros v m Hist; repeat match goal with
      | |- accessible S64 ?a v = true /\ word_at v ?a = _ /\ _ =>
        destruct (word v m a Hist ltac:(unfold fixed;intros;lia)) as [? Eq]; rewrite Eq; clear Eq; split;[assumption|]; split;[reflexivity|]
      end; apply (word v m _ Hist); unfold fixed; intros; lia.
  - exact (getters D i).
  - intros v m Hist. exists 32. split; [reflexivity|]. split; [vm_compute;easy|].
    apply all_mapped_spec. intros k I. change (0 <= k < 4) in I. apply (fixed_bytes _ _ Hist). left. lia.
  - intros K v t _ Call. injection Call as E. subst t. split.
    + split; [constructor; unfold kept_regs; auto|reflexivity].
    + intros m ro arrays Hist [Auth _] Heap. split; [exact Hist|].
      split; [exact Heap|]. split; [exact Auth|]. split; auto.
  - intros name Report v t [_ ->]. repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
  - intros name Partial v t [_ ->]. repeat destruct Partial as [Bad|Partial]; try discriminate. contradiction.
  - intros c name v t Eq _ Call. apply checked_valid in Eq as [_ ->].
    injection Call as E. subst t. split; [auto|]. split; [auto|]. split; [auto|].
    split; [auto|]. split; [intros x Meta; auto|]. split; [unfold frame_storage; repeat split|].
    split; [reflexivity|]. intros n g flag Entry x Range. split; reflexivity.
  - intros c name v t Eq _ Call _ x _. apply checked_valid in Eq as [_ ->]. injection Call as <-. now split.
  - intros name v Eq. apply checked_valid in Eq as [_ ->]. discriminate.
  - reflexivity.
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [_ Bad]; discriminate.
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [_ Bad]; discriminate.
  - intros name c v K m ro arrays [_ Bad]; discriminate.
Qed.
