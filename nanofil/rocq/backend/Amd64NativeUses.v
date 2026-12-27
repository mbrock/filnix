(** We start at a heap operation paired with a [[check]].
    Every visit to its machine code inherits the comparisons
    that the compiler emitted. When a [[half_check|half check]]
    omits one comparison, we can supply the missing evidence
    by following an earlier visit in the same execution.

    We also handle accesses that reuse a check
    and therefore have no adjacent guard. The two emitters use
    different moves, but the same evidence suffices for both. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Guarded Amd64ReusedCheck Amd64Procedure
  Amd64LoopGuard Amd64LoopOperand Amd64LoopAttempt Amd64NativePolicy Amd64NativeOperand
  Amd64NativeSite Amd64NativeCompilation Amd64NativeStack Amd64AtomicAttempt Amd64StackAtomic
  Amd64NativeAtomic Amd64StackOperand Amd64NativeTransfer Amd64NativeTransferStack
  Amd64NativeRenew Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReusePlan
  Amd64NativeReuseSites Amd64NativeReuseTransfer Amd64PointerReadAttempt
  Amd64PointerStoreAttempt Amd64ScalarMove Amd64X87Operand.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The comparison that a half check omits

    For a full or scheduled check we need no history.
    For a half check the earlier visit can itself have used
    a half check. Its chain must start with a full check. *)

Definition previous_visits rt hs entry code s first side n :=
  forall bd, side = Some bd ->
    forall k v, arrives rt hs entry code s k first v ->
    exists earlier old span prior align d,
      earlier < k /\
      guarded_history rt hs entry code s earlier old span prior align /\
      follows_span old v bd span n d.

Lemma restored_entry rt hs entry code s pc cx side n r al x need :
  let prefix := guard_lines cx side n r al in
  let first := pc + List.length prefix in
  supported_check n al -> covers_operand x need n r al ->
  placed_at code pc prefix ->
  previous_visits rt hs entry code s first side n ->
  tested_entry rt hs entry code s first None x need.
Proof.
  intros prefix first Span Covers Guard Previous k v Here.
  apply (native_policy_covers _ _ _ _ _ _ _ Covers).
  refine (proj2 (history_policy rt hs entry code s k v n r al _)).
  destruct side as [bd|].
  - destruct (Previous bd eq_refl k v Here)
      as (i & old & width & prior & align & d & Before & Visit & Past).
    exact (SubsequentGuard _ _ _ _ _ pc cx k v n r al i old width prior align
      bd d Span Guard Here Before Past Visit).
  - exact (InitialGuard _ _ _ _ _ pc cx k v n r al Span Guard Here).
Qed.

(** ## Moving from the guard to the operand

    Integer, single and double transfers all use integer moves.
    We follow the bytes without interpreting them as numbers.
    An extended transfer uses ten bytes through the x87 stack.
    An ordinary pointer read looks up a second word in shadow
    storage. An atomic pointer operation passes both input words
    to a helper. We can examine the arguments before the call
    returns or faults. *)

Definition at_operands rt hs entry code s first em b i ac side x need :=
  let setup := match em with
               | ReuseAllocated rc => native_setup rc
               | ReuseStack cx => stack_setup cx
               end in
  tested_entry rt hs entry code s first side x need /\
  tested_pointer_reads rt hs entry code s first side ac /\
  tested_pointer_stores rt hs entry code s first side em b (decimal i) ac /\
  scalar_attempts rt hs entry code s first side x need em ac /\
  tested_extended rt hs entry code s first em ac side x need /\
  routed_integer rt hs entry code s first side x need ac (reuse_moves em ac) /\
  tested_calls rt hs entry code s first side x need setup ac /\
  (side = None ->
    full_attempts rt hs entry code s first (reuse_moves em ac) ac x need).

Lemma tested_operands rt hs entry code s first em b i ac side x need raw q v :
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  placed_at code first (reuse_body em b i ac) ->
  tested_entry rt hs entry code s first side x need ->
  at_operands rt hs entry code s first em b i ac side x need.
Proof.
  intros Selected Raw Body Entry.
  split; [exact Entry|].
  split.
  { destruct em as [rc|cx].
    - eapply pointer_read_attempts; [exact Selected|exact Raw|exact Body|exact Entry].
    - eapply stack_pointer_read_attempts; [exact Selected|exact Raw|exact Body|exact Entry]. }
  split.
  { destruct em as [rc|cx].
    - eapply pointer_store_attempts; [exact Selected|exact Raw|exact Body|exact Entry].
    - eapply stack_pointer_store_attempts; [exact Selected|exact Raw|exact Body|exact Entry]. }
  split.
  { eapply scalar_route; [exact Selected|exact Raw|exact Body|exact Entry]. }
  split.
  { eapply extended_paired; [exact Body|exact Entry]. }
  split.
  { eapply routed_attempt; [exact Selected|exact Raw| |exact Body|exact Entry].
    apply reuse_payload_layout. }
  split.
  - destruct em as [rc|cx].
    + exact (native_atomic_calls _ _ _ _ _ _ _ _ _ rc b (decimal i) _ Body Entry).
    + exact (stack_atomic_calls _ _ _ _ _ _ _ _ _ cx b (decimal i) _ Body Entry).
  - intros ->. destruct em as [rc|cx].
    + eapply full_attempt_safe; [exact Selected|exact Raw|exact Body|exact Entry].
    + eapply stack_full_attempt_safe; [exact Selected|exact Raw|exact Body|exact Entry].
Qed.

Definition paired_attempts code (pre : list line) em b i ac side n r al x need :=
  let prefix := guard_lines (reuse_context em) side n r al in
  let first := List.length pre + List.length prefix in
  placed_at code first (reuse_body em b i ac) /\
  forall rt hs entry s,
    at_operands rt hs entry code s first em b i ac side x need /\
    (previous_visits rt hs entry code s first side n ->
      at_operands rt hs entry code s first em b i ac None x need).

Theorem checked_operands code pre em b i ac post side n r al x need raw q v :
  let prefix := guard_lines (reuse_context em) side n r al in
  supported_check n al -> covers_operand x need n r al ->
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  code = pre ++ prefix ++ reuse_body em b i ac ++ post ->
  paired_attempts code pre em b i ac side n r al x need.
Proof.
  intros prefix Span Covers Selected Raw Code.
  assert (Guard : placed_at code (List.length pre) prefix).
  { rewrite Code. apply placed_in_piece. }
  pose proof (Amd64NativeStack.after_prefix _ _ _ _ _ Code) as Body.
  split; [exact Body|]. intros rt hs entry s. split.
  - eapply tested_operands; [exact Selected|exact Raw|exact Body|].
    intros k w Here. eapply native_policy_covers; [exact Covers|].
    exact (arrival_native _ _ _ _ _ _ _ _ _ _ _ _ _ Span Guard Here).
  - intro Previous. eapply tested_operands; [exact Selected|exact Raw|exact Body|].
    exact (restored_entry _ _ _ _ _ _ _ _ _ _ _ _ _ Span Covers Guard Previous).
Qed.

(** ## Finding the same instructions in the output

    We fix the machine instructions from the final IR before
    considering any execution. The emitter is the one the
    compiler chose for the function. Its register assignment,
    if it has one, has passed the allocation checks. *)

Definition paired_use f pl code b raw q v side n r al x need :=
  exists ac pre em i post,
    let label := b_label b in
    let prefix := guard_lines (reuse_context em) side n r al in
    reuse_emission f pl em /\
    Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac /\
    code = pre ++ prefix ++ reuse_body em label i ac ++ post /\
    paired_attempts code pre em label i ac side n r al x need.

Theorem paired_use_from_site f pl code b raw q v side n r al x need :
  supported_check n al -> covers_operand x need n r al ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  heap_implementation f pl code b raw q v side n r al x need ->
  paired_use f pl code b raw q v side n r al x need.
Proof.
  intros Span Covers Raw (ac & pre & i & post & Selected & Implementation).
  destruct (setjmp_func f) eqn:Stack.
  - destruct Implementation as (Code & Site & _).
    exists ac,pre,(ReuseStack (plan_ctx pl)),i,post.
    split; [exact (conj Stack eq_refl)|]. split; [exact Selected|]. split; [exact Code|].
    eapply checked_operands; [exact Span|exact Covers|exact Selected|exact Raw|exact Code].
  - destruct Implementation as (rc & Homes & Code & _).
    exists ac,pre,(ReuseAllocated rc),i,post.
    split; [exact (conj Stack Homes)|]. split; [exact Selected|]. split; [exact Code|].
    eapply checked_operands; [exact Span|exact Covers|exact Selected|exact Raw|exact Code].
Qed.

Definition reused_use f pl code pb ac :=
  exists p pre em i post b raw q x need,
    let label := pb_label pb in
    access_place ac = AtValue p /\ reusable_kind ac /\
    reuse_emission f pl em /\
    In b (fn_blocks f) /\ b_label b = label /\ In raw (b_insts b) /\
    Validate.raw_access raw = Some (q,x,Fuse.access_offset ac,need) /\
    Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac /\
    code = pre ++ reuse_lines em label i ac ++ post /\
    forall rt hs entry s z n t,
      let first := List.length pre in
      let pc := first + reuse_offset em p ac in
      scalar_payload ac = Some z ->
      arrives rt hs entry code s n pc t ->
      authorized_reuse rt hs entry code s first em ac p x need raw q z n t.

Theorem reused_use_from_site f pl code pb ac :
  reuse_implementation f pl code pb ac -> reused_use f pl code pb ac.
Proof.
  intros (p & pre & em & i & post & Place & Kind & _ & Origin & Emitter & Code & _).
  destruct Origin as (b & raw & q & x & need & pr & Member & Label & Here & Raw &
                      Reusable & Choice & Selected).
  exists p,pre,em,i,post,b,raw,q,x,need.
  split; [exact Place|]. split; [exact Kind|]. split; [exact Emitter|].
  split; [exact Member|]. split; [exact Label|]. split; [exact Here|].
  split; [exact Raw|]. split; [exact Selected|]. split; [exact Code|].
  intros rt hs entry s z n t first pc Width Seen.
  eapply (scalar_reused_transfer _ _ _ _ _ _ _ (pb_label pb) i);
    [exact Place|exact Selected|exact Raw|exact Width| |exact Seen].
  rewrite Code. apply placed_in_piece.
Qed.
