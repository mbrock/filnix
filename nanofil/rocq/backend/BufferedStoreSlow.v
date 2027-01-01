(** Both runtime calls may collect objects that the program no longer
    needs. Neither may overwrite the stack slot where the processor
    saves the [[aux]] array address between calls. *)
From Backend Require BufferedAccess BufferedBase BufferedFrame.

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64Barrier Amd64Ensure Amd64File Amd64AuditCompiler Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectCopy SelectFile SelectFragment SelectMoves
  SelectStoreState SelectStoreHelper.
From Backend Require SelectPollFrame.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

From Backend Require Import SelectStoreSlow.
From Backend Require RootSaved PacketRoot ProviderRoot PacketTransfer RootKind BufferEntry.
From Backend Require Import BufferedStoreState BufferedStoreHelper.

Lemma pending_body {rt os} (a : addresses rt (output_lines os)) w md c inner s l base ro K arrays u pl rc :
  let sy := Abi.module_symbols md in let f := lf_fn (lc_frame l) in
  pending_store a w md c inner s l base ro K arrays u -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (function_placement sy f) rc s (after_poll (lf_store (lc_frame l)) u) u.
Proof.
  intros sy f [State _ _ _ _ _ _] Plan Ctx.
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  change (Abi.lower_function sy f = Some pl') in P. change (allocated_context sy f pl' = Some rc') in C.
  rewrite Plan in P. injection P as <-. rewrite Ctx in C. now injection C as <-.
Qed.

(** A store can call two helpers. We keep their contract here so that
    both calls use the same test for a target outside the program. *)
Record store_site_with {rt os} (a : addresses rt (output_lines os)) (sites : world -> Syntax.module -> function_call -> Prop) w md c inner f pl rc base m : Prop := {
  site_valid_by : validated md;
  site_plain_by : plain_module md;
  site_reads_by : no_dropped_reads md;
  site_built_by : compiles_to_amd64 md (output_lines os);
  site_honest_by : honest w rt;
  site_ready_by : BufferedAccess.setup w md c inner;
  site_outside_by : returns_outside a c /\ sites w md c;
  site_function_by : In (IFunc f) md;
  site_plan_by : Abi.lower_function (Abi.module_symbols md) f = Some pl;
  site_context_by : allocated_context (Abi.module_symbols md) f pl = Some rc;
  site_check_by : SelectPollFrame.check (function_placement (Abi.module_symbols md) f) rc = true;
  site_object_by : exists obj, object_region base (m_regions m) = Some obj /\ r_life obj = Live
}.

Definition store_site_by {rt os} (a : addresses rt (output_lines os)) (mode : routing a) :=
  store_site_with a (fun w md => BufferedBase.support w md os a mode).

Theorem slow_store_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c inner ge (mode : routing a) rep pc u
    w md K ro arrays s f st locals cs b ins j m fuel pl rc name base :
  let l := at_inst f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c in
  store_site_by a mode w md c inner f pl rc base m -> pending_store a w md c inner s l base ro K arrays u -> tls u = tls s ->
  (name = ensure_helper /\ reg64_at u RSI + 16 = addr base \/ name = barrier_helper) ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some (ins0 "call" [plt name]) ->
  (forall t K' arr, reaches mode c (S pc) t -> pending_store a w md c inner s l base ro K' arr t -> frame_words rc s u t ->
    (name = ensure_helper -> arr base = reg64_at t RAX /\ arr base <> 0) ->
    (name = barrier_helper -> arr = arrays) -> run (cuts os md (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros l run [Valid Plain Reads Built Honest Ready Out Fn Plan Ctx Check [obj [Found Life]]] Pending TLS Args Reach Line Done.
  pose proof (pending_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pending Plan Ctx) as Body.
  destruct Pending as [State Intact Back Heap Roots Older Scanned Free Dest [Apart [Alive Point]]].
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  pose proof (body_frame _ _ _ _ _ Body) as Frame. pose proof (proj1 Frame) as BP.
  eapply (BufferedStoreHelper.store_call_by a c inner ge mode rep pc u w md K ro arrays s f st (after_poll st u) locals cs b ins j m fuel pl rc name base obj);
    [exact Valid|exact Plain|exact Reads|exact Built|exact Honest|exact Ready|exact Out|exact Fn|exact Plan|exact Ctx|exact Check|
     exact State|exact Back|exact Heap|now rewrite BP|exact Older|exact Scanned|exact Free|exact TLS|exact Found|exact Life|now rewrite BP|
     exact Args|exact Reach|exact Line|].
  intros t K' arr next At Storage Subset Member Trace Result Same Map Active Ret Live Wait Rows Release.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & Low & T & Lim & _).
  assert (Kept : BufferedFrame.intact c inner t).
  { intros x Range. rewrite <- Intact by exact Range. unfold BufferedFrame.window in Range.
    destruct (BufferedAccess.limits _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as (_ & DisjointTLS & _).
    apply (proj1 (proj2 Storage)).
    - left. change (limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8 + 8*0). lia.
    - change (~ (tls (call_machine c) <= x < tls (call_machine c) + 24)). lia.
    - pose proof (proj1 (proj2 Frame)). pose proof (exit_nonneg _ _ _ Area). unfold at_slot in *.
    destruct Args as [[-> _]| ->]; change (stack u + 0 <= x /\ True /\ True); intuition lia. }
  destruct Storage as (_ & Stack & _ & _ & Meta & _).
  assert (Words : frame_words rc s u t).
  { intros d Range. apply read_at_agree. intros i I. cbn in I. pose proof (exit_apart _ _ _ Area).
    pose proof (exit_limit _ _ _ Area). pose proof (proj1 (proj2 Frame)). unfold at_slot in *.
    apply Stack; [apply lent_stack; cbn [PacketTransfer.physical call_machine]; unfold stack_slack; lia|cbn [PacketTransfer.physical call_machine];lia|].
    destruct Args as [[-> _]| ->]; change (stack u + 0 <= stack s - 8 - d + i /\ True /\ True); intuition lia. }
  assert (Slots : same_slots (function_placement (Abi.module_symbols md) f) s u t).
  { intros n k d M O. apply Words. exact (proj1 (proj2 (body_homes _ _ _ _ _ Body n k _ M O))). }
  assert (Normal : active_frame w md os a inner s (physical l t) t).
  { eapply normalize with (st:=after_poll (after_poll st u) t); [exact Ready|exact Active|].
    intros [r| |] X Y; try reflexivity. destruct r; try reflexivity; congruence. }
  apply (Done t K' arr At); try assumption. constructor; try assumption.
  - destruct (here _ _ _ _ _ _ _ _ Active) as (pl' & rc' & P & C & After).
    rewrite (proj1 (body_frame _ _ _ _ _ After)) in Live. exact Live.
  - intros J New. apply Dest. eapply slot_demands; [| |exact New].
    + intros n k d M O. symmetry. now apply (Slots n k d).
    + intros x M. destruct (Meta x M). now split.
  - eapply keep_private; [exact State|exact (here _ _ _ _ _ _ _ _ Normal)|exact (Trace Alive Apart)|exact Alive|exact Point|exact Meta|].
    intros p r g P C. change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P.
    rewrite Plan in P. injection P as <-. change (allocated_context (Abi.module_symbols md) f pl = Some r) in C.
    rewrite Ctx in C. injection C as <-. intros d Safe _ _. apply Words. exact (slot_range _ _ _ _ Safe).
Qed.
