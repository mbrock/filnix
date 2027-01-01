(** The packet sender passes nine pointers to a function with four
    named parameters. Its adapter calls a private [[frame]] after the
    promotion helper copies the arguments. We check the emitted code
    and the public caller's obligations together. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Plan Regs Amd64Flow Amd64File Amd64Word Amd64Machine Amd64Memory Amd64Step
  Amd64Procedure Amd64AuditCompiler Amd64Compiled Amd64LoopGuard Gimso SelectTerms SelectRuntime
  SelectCrossEdge FunctionImage SelectRouting SelectDriver PacketFixture PacketImage PacketHeap
  PacketPlacement PacketSpace PacketStates PacketSeed.
From Backend Require RootProvider RootKind PacketRoot ImagePolicy ImageSelection PacketAsk LeafServices
  PacketRuntime PacketLinks SelectFastCall SelectInv SelectVariadicSave SelectVariadicRoute.
Import ListNotations.
Local Open Scope Z_scope.

Definition pieces := Eval vm_compute in
  match force_pieces (module_code_allocated other) with Some os => os | None => [] end.
Definition mode D := ImageSelection.mode pair locate units relocate (ImageViews.constant shared)
  PacketImage.lookup dst D linked (LeafServices.services dst).
Definition support D := RootKind.support (rebind shared D) other pieces target (mode D).

(** The entry contract covers the promotion helper with the physical
    loan. A body asks only about the sites it can actually reach. *)
Lemma laws D c : entry pair locate relocate (rebind shared D) dst c ->
  PacketRoot.stack_space (rebind shared D) c /\ support D c.
Proof.
  intros (_ & Admissible & _ & Sites). split; [exact (proj1 (stack_laws D dst c Admissible))|].
  intros p l nm u m Honest Built Out [_ Reach].
  exact (ImagePolicy.lender_sites pair locate relocate (rebind shared D) dst c Sites p l nm u m Honest Built Out Reach).
Qed.

(** The indirect call through the body object stays in this file. *)
Lemma local_body D v : line_at target (word_at v (get_reg S64 RSI v)) = Some 5%nat ->
  stays (mode D) SelectFastCall.indirect_line v.
Proof.
  intro At. change (ImagePolicy.leaves pair locate relocate dst SelectFastCall.indirect_line v = false).
  unfold ImagePolicy.leaves,foreign,destination.
  assert (Decode : file_decode (code (pair dst)) SelectFastCall.indirect_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
  rewrite Decode. unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range.
  destruct (accessible S64 (get_reg S64 RSI v) v); [|reflexivity].
  unfold FunctionImage.lookup. change (line_at (addr (pair dst)) (word_at v (get_reg S64 RSI v)) = Some 5%nat) in At. rewrite At. reflexivity.
Qed.

Definition first_block := hd_error (fn_blocks leaf).
Definition packet D c := exists b ws res, first_block = Some b /\
  RootProvider.ready (rebind shared D) other pieces target (mode D) leaf_env c (support D)
    q item0 b [] image0 ws res 41472 (fun x => locate x = None).

(** The public label selects the adapter. Its private call goes to the
    prologue before the first block, outside the adapter's own code. *)
Lemma prepared D c : call_function c = leaf -> call_label c = call_label child ->
  entry pair locate relocate (rebind shared D) dst c -> PacketRoot.Generic.ready (rebind shared D) other c -> packet D c.
Proof.
  intros Fn Label Entry Ready. destruct (laws _ _ Entry) as [Space Sites].
  destruct Entry as (Honest & _ & Out & Services).
  unfold packet. let b := eval vm_compute in first_block in lazymatch b with Some ?x => exists x end.
  let result := eval vm_compute in (Abi.public_object leaf) in
    lazymatch result with Some (GenericOnly _ ?ws ?res) => exists ws,res end.
  split; [reflexivity|]. unfold RootProvider.ready,RootProvider.rows. cbv zeta. rewrite Fn,Label.
  split; [exact Ready|]. split; [exact Space|]. split; [exact Sites|]. split; [exact Honest|].
  split.
  { destruct (build dst) as (V & [Plain Reads] & _ & Env). exact (conj V (conj Plain (conj Reads (environment_base _ _ _ Env)))). }
  do 3 (split; [vm_compute; reflexivity|]).
  split.
  { match goal with |- placed_at _ _ ?body => exact (placed_in_piece (firstn 54 right_code) body (skipn (54 + List.length body) right_code)) end. }
  split; [exact Out|]. split.
  { intros p l nm u m H Build Return [_ Reach].
    exact (ImagePolicy.lender_sites pair locate relocate (rebind shared D) dst c Services p l nm u m H Build Return Reach). }
  split; [vm_compute; left; reflexivity|].
  do 16 (split; [vm_compute; easy|]).
  destruct (PacketLinks.adapter D) as (p & Link & Own & _).
  change (Some 41472 = Some p) in Link. injection Link as <-.
  split; [reflexivity|]. split; [exact Own|].
  split.
  { intros v t (_ & Fix & _). destruct (PacketRuntime.read_fixed v 41472 Fix ltac:(lia) ltac:(lia)) as [M H].
    split; [exact M|]. unfold word_at in H. rewrite H. vm_compute; reflexivity. }
  split; [exact (local_body D)|]. split; [left; change (5 <= 62)%nat; lia|].
  match goal with |- forall i, (?lo <= i < ?hi)%nat -> _ =>
    assert (Check : forallb (fun k => negb (cuts pieces other k)) (seq lo (hi-lo)) = true) by (vm_compute;reflexivity) end.
  rewrite forallb_forall in Check. intros i I. exact (proj1 (Bool.negb_true_iff _) (Check i ltac:(rewrite in_seq;lia))).
Qed.

(** Only the second file defines a variadic function. Its public label
    fixes the entry point for every call admitted by the image. *)
Theorem provider i D c : entry pair locate relocate (rebind shared D) i c ->
  PacketRoot.Generic.ready (rebind shared D) (program (pair i)) c -> i = dst /\ packet D c.
Proof.
  intros Entry Ready. destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (Member & Adapter & _).
  unfold PacketRoot.adapter in Adapter. apply Bool.andb_true_iff in Adapter as [Variadic Label].
  apply String.eqb_eq in Label.
  destruct (either_file i) as [->| ->]; destruct Member as [Eq|[]]; injection Eq as Fn.
  - rewrite <- Fn in Variadic. discriminate.
  - split; [reflexivity|]. rewrite <- Fn in Label. exact (prepared D c (eq_sym Fn) Label Entry Ready).
Qed.

(** The actual call made by the sender meets the same conditions. *)
Example instance : packet D' child.
Proof.
  destruct PacketAsk.packet_entry as (_ & _ & _ & _ & _ & Ready & Entry & _).
  exact (prepared D' child eq_refl eq_refl Entry Ready).
Qed.
