(** When free rejects a pointer, the library must report the same
    error as the IR. We check where the call goes and what happens
    on each path. Only a successful call returns to the caller. *)
From Backend Require BufferedAccess BufferedHistory BufferedBase BufferedFrame FixedSender SelectRuntime SelectMap PacketTransfer
  BufferedFreeExit.
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines
  Amd64AuditDecode Amd64AuditEffect Located LocatedAllocation Gimso SelectTerms SelectRep SelectFile SelectFragment
  SelectStack SelectReturn SelectCall SelectDriver SelectInv SelectResult SelectRetained SelectJump OpenIR OpenLocated OpenReplay
  SelectImportRoots SelectThunkExit SelectImportFrame SelectImport SelectImportResume SelectOutsideCall
  SelectFree SelectFreeStep SelectFreeExit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Theorem free_call_run {result : FileCall.exit_contract} {after : lconfig -> Prop} w md os {rt} (a : addresses rt (output_lines os)) ge c root l site src p pc u entry parent before
    pl rc ls K ro arrays out exit resume addr :
  let base := call_machine c in let lo := layout_of md in let f := lf_fn (lc_frame l) in
  let links := frame_link rc parent :: ls in
  program_ok md ge -> BufferedAccess.setup w md c root -> BufferedHistory.history md ge l after ->
  frame_ready l -> local_objects f = [] -> call_at l site -> site_result site = CVoid -> invocation md ge l site src p ->
  SelectRuntime.honest w rt -> accessible S64 (get_reg S64 RSI u) u = true ->
  SelectRuntime.word_at u (get_reg S64 RSI u) = addr -> line_at a addr = None -> external_at a addr = Some implementation ->
  label_pc (output_lines os) out = Some exit -> line_at a (caller_pc entry) = Some resume ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> active_frame w md os a root parent l before -> FixedSender.backed c before ->
  suspended md (call_machine root) (lc_callers l) parent before ls rc entry entry -> stack entry + 8 = get_reg S64 RBP entry - depth rc ->
  thunk_saves entry u -> tls u = tls base -> top_link base u = top_link entry entry ->
  chain md (call_machine root) (waiting_calls l site) entry u links -> callers_linked w (call_machine root) u u -> FixedSender.backed c u ->
  (chain md (call_machine root) (lc_callers l) parent before ls /\ waiting_all w md K (lc_mem l) ro before (lc_callers l) ls /\ SelectRuntime.metadata_kept w base before) ->
  Forall2 (waiting w md K (lc_mem l) ro u) (waiting_calls l site) links -> retained_on w md c l u K ro arrays ->
  SelectMap.mapped_slots w base K (lc_mem l) u ->
  SelectRuntime.lock_state w (bytes u) (tls base) = SelectRuntime.released -> offered w (PacketTransfer.physical c) K (lc_mem l) ro arrays u p ->
  (match call_helper rt implementation u with
   | Some t => returns w (PacketTransfer.physical c) K (lc_mem l) ro arrays u p t
   | None => exists stop, helper_stop rt implementation u = Some stop /\ stops_at (lc_mem l) u p stop end) ->
  fragment result a root ge lo (fun dst last v => dst = None /\ last = l /\
    fragment result a root ge lo (fun jmp here z => jmp = Some (Named out) /\ here = l /\
      fragment result a root ge lo (fun ret at_ret t => ret = Some (Resume resume) /\ at_ret = l /\
       (forall x, BufferedFrame.window c root x -> bytes t x = bytes u x) /\
       BufferedFreeExit.resumed (result:=result) (after:=after) w md os a ge c root l site t parent rc resume)
      epilogue exit here z) [ins0 "jmp" [sym out]] (S pc) last v) [fast_line] pc l u.
Proof.
  intros base lo f links Program Ready History Control Objects At Void Site Honest Access Word Local External Label Addr
    Plan Ctx Framed NZ State Map Suspended SP Saves TLS Head Chain Linked Back Frames All Heap Slots Lock Offer Library.
  pose proof Offer as (Range & _ & _ & _ & _ & Row & _).
  change (call_machine (PacketTransfer.physical c)) with (call_machine c) in Range.
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & _ & Lim & _).
  pose proof (proj1 (SelectRuntime.linked_functions _ _ Honest _ _ Row)) as Symbol.
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High.
  assert (AddrOf : effective_address (mkAddress RSI 0) u = get_reg S64 RSI u).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r. apply wrap_small,get_reg_range. }
  split.
  { exists (Extra (Indirect (mkAddress RSI 0))). split; [reflexivity|]. intros x z r [Read|[_ Write]].
    - injection Read as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists free_name,(get_reg S64 RSI u - 16). split; [exact Symbol|]. right. right. left. cbn [access_address]. lia.
    - change (Some (wrap S64 (stack u - 8),8,Syntax.Write) = Some (x,z,r)) in Write.
      destruct (BufferedAccess.limits _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as (Low & _).
      pose proof Saves as (_ & Size & _).
      pose proof (get_reg_range S64 RSP u) as Fit. fold (stack u) in Fit.
      rewrite wrap_small in Write by lia. injection Write as <- <- <-. left. left. rewrite Lim. intuition lia. }
  intro h. unfold SelectRuntime.word_at in Word.
  rewrite (indirect_external a h pc fast_line (mkAddress RSI 0) u implementation eq_refl
    ltac:(now rewrite AddrOf) ltac:(now rewrite AddrOf,Word) ltac:(now rewrite AddrOf,Word)).
  assert (Name : reporter_reason implementation = None /\ String.eqb implementation "filc_optimized_access_check_fail" = false)
    by (vm_compute; now split).
  rewrite (proj1 Name),(proj2 Name). unfold helper_result.
  destruct (call_helper rt implementation u) as [v|].
  2: { destruct Library as (why & Stop & Allowed). unfold without_return,runtime_stop. rewrite Stop.
       destruct (stopped _ _ _ _ Allowed) as [->|(reason & Trap & Match)]; [now left|].
       right. exists l,reason. split; [apply rt_refl|]. split; [exact (refused _ _ _ _ _ _ _ Site Trap)|now left]. }
  destruct (BufferedFreeExit.free_exit (result:=result) (after:=after) w md os a ge c root l site src p u v entry parent before pl rc ls K ro arrays resume Program Ready History
    Control Objects At Void Site Plan Ctx Framed NZ State Map Suspended SP Saves TLS Head Chain Linked Back Frames All Heap Slots Lock Offer Library)
    as (Saved & Same & Done).
  exists l. split; [apply rt_refl|]. left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  apply jump_line with (last:=l); [now exists exit|apply rt_refl|]. split; [reflexivity|]. split; [reflexivity|].
  pose proof (get_reg_range S64 RSP u) as Nonneg. fold (stack u) in Nonneg. pose proof Saves as (_ & Low & _).
  eapply conclude; [exact (return_to_caller a root ge lo l exit resume entry v ltac:(lia) ltac:(lia) Saved Addr)|].
  intros dst last t (-> & -> & ->). split; [reflexivity|]. split; [reflexivity|now split].
Qed.
