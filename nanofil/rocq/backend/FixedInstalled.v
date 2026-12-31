(** The adapter saves RBX and pushes a return address below the public
    stack pointer. We check that the resulting fast call can read its
    arguments without disturbing the thread header or heap metadata. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64ProcedureLoop Amd64File Gimso SelectRep SelectStack SelectGenericRead
  SelectGenericEntry SelectRuntime Amd64StaticUsesLines.
From Backend Require SelectHomes BufferBody.
From Backend Require FixedActivation FixedSender FixedPacket FixedTransfer.
Local Open Scope Z_scope.

Lemma installed w md c how need h t pc label K ro zs pl rc :
  let s := call_machine c in let f := call_function c in let u := push_address t pc in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  validated md -> FixedActivation.fixed_ready w md c how ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  receipt (home_lower w K (call_memory c) ro s) (fn_params f) (call_arguments c) zs t ->
  SelectGenericRead.installed (ready_bank c s need h) t pop ->
  stack u + 16 + pop = stack s /\ tls u = tls s /\ limit u = limit s /\
  limit s - stack_slack + 8 <= stack u /\ depth rc + 8 + 16 <= stack u + 16 /\
  tls u + 24 <= size_modulus S64 /\ metadata_kept w s u /\
  public_packet w (mkFunctionCall label f (call_arguments c) (call_memory c) u) K ro.
Proof.
  intros s f u pop Valid Ready Plan Ctx Read (Range & _ & Pos & Map & Keep & Same).
  pose proof Ready as ((_ & Room) & site & xs & (Member & Fixed & _ & Body & _) & _).
  destruct (FixedSender.bounds _ _ _ _ Ready) as (_ & _ & Base & Sep & _).
  pose proof (Room _ _ Plan Ctx) as Bound. fold s f pop in Bound. fold s in Base,Sep.
  assert (SP : stack (ready_bank c s need h) = stack s - 8).
  { change (wrap S64 (wrap S64 (stack s - 8)) = stack s - 8).
    rewrite wrap_wrap,wrap_small; [reflexivity|pose proof (get_reg_range S64 RSP s); unfold stack in *; lia]. }
  assert (Low : 8 <= stack t) by lia.
  assert (Delta : stack u + 16 + pop = stack s) by (unfold u; rewrite pushed_stack by exact Low; lia).
  assert (TLS : tls u = tls s).
  { unfold tls,u,push_address. rewrite get_set_reg_other by discriminate.
    change (get_reg S64 RDI t = get_reg S64 RDI s). rewrite Keep by (cbn; intuition discriminate). reflexivity. }
  assert (Outside : forall x, x < stack u \/ stack s <= x -> bytes u x = bytes s x).
  { intros x Away. unfold u in Away. unfold u,push_address. cbn [bytes set_reg set_bytes].
    rewrite wrap_small by (pose proof (get_reg_range S64 RSP t); unfold stack in *; lia).
    rewrite pushed_stack in Away by exact Low. unfold write_at. rewrite write_bytes_outside by (cbn; lia).
    rewrite Same by lia. change (write_at S64 (bytes s) (stack s - 8) (get_reg S64 RBX s) x = bytes s x).
    apply write_bytes_outside. cbn; lia. }
  assert (Limit : limit u = limit s).
  { unfold limit. rewrite TLS. apply read_at_agree. intros i I. apply Outside. change (0 <= i < 8) in I. lia. }
  assert (Meta : metadata_kept w s u).
  { intros x X. split; [|exact (f_equal (fun g => g x) Map)]. apply Outside.
    pose proof (proj2 (proj2 (proj2 (BufferBody.origins _ _ _ Body)) x X)) as Apart.
    unfold reserved in Apart. fold s in Apart. lia. }
  destruct (FixedActivation.inner_room _ _ _ _ u Room Plan Ctx Delta Limit) as [Floor Extent].
  rewrite Limit in Floor. do 5 (split; [assumption|]). split; [eapply FixedTransfer.thread_top; eassumption|].
  split; [exact Meta|]. exact (FixedPacket.receive _ _ _ _ _ _ _ _ _ _ _ _ Valid Member Fixed Read Low Meta).
Qed.
