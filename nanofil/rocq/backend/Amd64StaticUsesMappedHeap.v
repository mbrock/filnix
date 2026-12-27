(** We take an occurrence of a heap access in the final IR
    and locate its guard and operand at the computed line
    index. The access may follow a full [[check]], a
    [[check_ahead|scheduled check]] or a [[half_check|half check]].

    Once the instruction sequence is fixed, every visit to
    the operand must pass through the guard. For a half check,
    earlier visits can supply the missing comparison. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate Evidence Walk Single Invariant.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Amd64Lowering
  Amd64Checks Amd64Access Amd64ReusedCheck Amd64Guarded Amd64ReusePosition
  Amd64SelectedAccess Amd64PairedLines Amd64LoopGuard Amd64LoopAttempt Amd64NativePolicy
  Amd64NativeOperand Amd64NativeSite Amd64NativeUses Amd64NativeReuseSetup
  Amd64NativeReuse Amd64NativeReuseSites Amd64StaticUses Amd64StaticUsesIndex
  Amd64StaticUsesSelect Amd64StaticUsesMap Amd64StaticUsesMappedKind.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The address before the guard

    When the selector combines a [[flight]] with a check,
    the address calculation becomes the beginning of this
    sequence. The second index of the combined instruction
    still names the access. *)

Definition before_guard rc ei v :=
  match ei with
  | EPlain _ _ => rflight_load rc v
  | EFlightFused _ _ _ o args lower _ _ =>
      rflight_addr_into rc o args None "rax" ++
      match lower with
      | LowerOf p => rlower_load rc p "rcx"
      | LowerNone => [ins "xor" "l" [reg "ecx"; reg "ecx"]]
      end
  end.

Lemma allocated_guard_layout rc b reads body ei v side n r al ac :
  access_place ac = AtValue v ->
  access_choice reads body (aligned_check side n r al) ac ei ->
  reinst_lines rc b ei = before_guard rc ei v ++
    guard_lines (rc_cx rc) side n r al ++ rraw_access rc b (decimal (last_index ei)) ac.
Proof.
  intros Place Choice.
  destruct Choice as [i|i d o args lower size rights align before after Pair Full Ptr Call Once].
  - destruct side; cbn [aligned_check reinst_lines rpinst_lines before_guard last_index];
      now rewrite Place.
  - destruct side; [discriminate|]. injection Full as -> -> ->.
    cbn [reinst_lines before_guard last_index]. now rewrite <- app_assoc.
Qed.

Definition heap_setup pl pb j em v side n r al ac setup :=
  match em with
  | ReuseStack cx => setup = flight_load cx v
  | ReuseAllocated rc =>
      exists ei, last_index ei = Z.of_nat j /\
        access_choice (plan_reads pl) (pb_insts pb) (aligned_check side n r al) ac ei /\
        setup = before_guard rc ei v
  end.

Lemma selected_guard_layout sy f pl pb j body v side n r al ac :
  access_place ac = AtValue v ->
  selected_lines sy f pl pb j (FFused (aligned_check side n r al) ac) body ->
  exists em setup,
    reuse_emission f pl em /\ heap_setup pl pb j em v side n r al ac setup /\
    body = setup ++ guard_lines (reuse_context em) side n r al ++
      reuse_body em (pb_label pb) (Z.of_nat j) ac.
Proof.
  intro Place. unfold selected_lines. destruct (setjmp_func f) eqn:Stack.
  - intros ->. exists (ReuseStack (plan_ctx pl)),(flight_load (plan_ctx pl) v).
    split; [exact (conj Stack eq_refl)|]. split; [reflexivity|].
    destruct side; cbn [aligned_check inst_lines]; now rewrite Place.
  - intros (rc & ei & _ & Homes & Id & Pick & ->).
    exists (ReuseAllocated rc),(before_guard rc ei v).
    split; [exact (conj Stack Homes)|]. split.
    + exists ei. exact (conj Id (conj Pick eq_refl)).
    + rewrite (allocated_guard_layout rc (pb_label pb) _ _ _ _ _ _ _ _ _ Place Pick), Id.
      reflexivity.
Qed.

(** ## The guard and the payload

    The computed prefix determines both positions. A visit
    to the payload inherits the checks made at this site.
    When the earlier visits supply all required bounds, the
    full transfer theorem applies as well. *)

Definition mapped_heap sy f pl code ordinal b k raw q v side n r al x need :=
  let j := plan_index (b_insts b) k in
  let i := Z.of_nat j in
  exists pb em setup ac pc,
    let start := pc + List.length setup in
    let guard := guard_lines (reuse_context em) side n r al in
    let first := start + List.length guard in
    let body := reuse_body em (b_label b) i ac in
    nth_error (pl_blocks pl) ordinal = Some pb /\ pb_label pb = b_label b /\
    nth_error (pb_insts pb) j = Some (PInst (FFused (aligned_check side n r al) ac)) /\
    reuse_emission f pl em /\ heap_setup pl pb j em v side n r al ac setup /\
    Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac /\
    located_lines sy f pl ordinal k = Some (pc,setup ++ guard ++ body) /\
    placed_at code pc setup /\ placed_at code start guard /\ placed_at code first body /\
    heap_at_line code first em (b_label b) i ac x need /\
    forall rt hs entry s,
      at_operands rt hs entry code s first em (b_label b) i ac side x need /\
      (previous_visits rt hs entry code s first side n ->
        at_operands rt hs entry code s first em (b_label b) i ac None x need).

Theorem heap_position sy md f pl code ordinal b k raw rest q x off need test v side n r al :
  Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  pending_check (b_insts b) k = Some test ->
  heap_test q v n r al side test ->
  positioned_use sy md f pl code ordinal b k raw q ->
  off = 0%Z /\ supported_check n al /\ covers_operand x need n r al /\
  mapped_heap sy f pl code ordinal b k raw q v side n r al x need.
Proof.
  intros Valid Fn Block Here Raw Pending Test
    (pb & fi & pc & lines & Plan & Label & At & Use & Position & Selection & Lines).
  unfold fused_use in Use. rewrite Pending in Use. destruct Use as (c & ac & -> & Pair).
  pose proof (paired_access_zero _ _ _ _ _ _ _ _ Raw Pair) as Zero. subst off.
  destruct (paired_heap _ _ _ _ _ _ _ _ _ _ Test Pair) as (-> & Span & Selected & Place).
  pose proof (raw_position_checked _ _ _ _ _ _ _ _ _ _ Valid Fn Block Here Raw) as Md.
  destruct (paired_position _ _ _ _ _ _ _ Md Fn Block Here Pending)
    as (entry0 & live & after & _ & _ & _ & Step & _).
  destruct (pending_before _ _ _ _ _ Here Pending) as (j & _ & Before).
  destruct (skipn_cons _ _ _ _ _ Before) as (Head & Next & _).
  pose proof (test_covers _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Md Fn Block
    (nth_error_In _ _ Head) Test Step Raw) as Covers.
  destruct (skipn_cons _ _ _ _ _ Here) as (Index & _).
  pose proof (validated_inst _ _ _ _ Valid Fn Block (nth_error_In _ _ Index)) as Well.
  destruct (selected_guard_layout _ _ _ _ _ _ _ _ _ _ _ _ Place Selection)
    as (em & setup & Emitter & Setup & Eq).
  rewrite Label in Eq. subst lines.
  destruct (placed_split _ _ _ _ Lines) as [Input BeforeGuard].
  destruct (placed_split _ _ _ _ BeforeGuard) as [Guard Body].
  pose proof (selected_heap_family _ _ _ _ _ _ _ _ Selected Raw Well) as Family.
  split; [reflexivity|]. split; [exact Span|]. split; [exact Covers|].
  exists pb,em,setup,ac,pc. intros start guard first body.
  split; [exact Plan|]. split; [exact Label|]. split; [exact At|].
  split; [exact Emitter|]. split; [exact Setup|]. split; [exact Selected|].
  split; [exact Position|]. split; [exact Input|]. split; [exact Guard|]. split; [exact Body|].
  split; [exact (transfers_at_heap _ _ _ _ _ _ _ _ Family Body)|].
  intros rt hs entry s. split.
  - eapply tested_operands; [exact Selected|exact Raw|exact Body|].
    intros tick w Visit. eapply native_policy_covers; [exact Covers|].
    exact (arrival_native _ _ _ _ _ _ _ _ _ _ _ _ _ Span Guard Visit).
  - intro Previous. eapply tested_operands; [exact Selected|exact Raw|exact Body|].
    exact (restored_entry _ _ _ _ _ _ _ _ _ _ _ _ _ Span Covers Guard Previous).
Qed.
