(** The caller reads the [[fast-generic-convention|adapter]] return cell
    at its own width. The packet-indexed handler will use this report
    to connect that read to the outcome of the same execution. No
    top-level theorem uses this proof yet. *)
From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome Amd64Procedure Amd64File
  Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated SelectRep SelectTerms SelectStack SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectMap SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety
  SelectFile SelectAdapterExit SelectRelease.
From Backend Require SelectInv SelectFileExit PacketRoot Ledger ProviderResult SelectLiveness.
Import ListNotations.
Local Open Scope Z_scope.

From Nanofil Require Import ExternalMachine.
From Backend Require BufferEntry LocatedLive LinkedIR.
From Backend Require Import ConvertedPath MissEntry IndexedReport.
From Backend Require PacketRun ConvertedResult.

(** Only a normal return owes the caller a result. *)
Definition returned E w ge site c why v raw m := match why with
  | Returned k => Ledger.account w (call_memory c) m /\ exists o, report_at E w ge c k v site raw o m
  | StackOverflow => True
  | AccessFailure => SelectRep.result AccessFailure v raw m end.

(** The adapter delivers the result of the execution that started with the saved packet. *)
Theorem deliver E w md ge c l v drop o K ro arr g h before flags site ys conv rc :
  let s := call_machine c in let r := fn_ret (call_function c) in let m := lc_mem l in
  let t := SelectAdapterExit.restored c r (released drop g v) s true h in
  entry w md c before flags site ys conv rc -> SelectInv.program_ok md ge -> path E md ge c ys (call_arguments c) l ->
  lc_callers l = [] -> lf_locals (lc_frame l) = [] -> lfinal ge (layout_of md) l o ->
  same_exit (Returned (caller_pc s)) o -> objects_fit (m_regions m) -> SelectFileExit.packet r o ->
  0 <= drop -> stack v + drop = stack s - 24 ->
  (forall x, In x [RBP;R14;R15] -> get_reg S64 x v = get_reg S64 x s) -> top_link s v = top_link s s ->
  exit_registers K ro m (Returned (caller_pc s)) v o ->
  (forall p, o = Ret (WPtr p) -> home_lower w K m ro t (get_reg S64 RCX v) (ptr_cap p)) ->
  retained_on w md c l t K ro arr -> SelectInv.callers_linked w s s t ->
  lock_state w (bytes t) (tls s) = SelectRuntime.released -> PacketRoot.backed c t ->
  word_at t (tls s) = limit s -> context_slots w s K m t (stack t) -> Ledger.account w (call_memory c) m ->
  finished (returned E w ge site) ge (layout_of md) c l (Procedure (Returned (caller_pc s))) t.
Proof.
  intros s r m t Ready (Valid & Plain & Reads & Env) (fuel & fr & st & Neg & Start & Load & Run)
    Empty NoLocal Final Exit Fit Packet Low Gap Saved Top Words Pin Heap Links Lock Back Limit Slots Account.
  destruct Ready as ((Member & Label & _) & (Test & _ & Conv & _) & _ & _ & Kind & _).
  apply Bool.andb_true_iff in Test as [_ Caller].
  destruct (PacketRun.packet_run E _ Valid Plain Reads _ _ (ys,call_arguments c) _ _ _ _ (proj1 Env)
    Member Start Load l Run) as (ir & Steps & Inv & Cut).
  pose proof (proj1 Env) as Eq. subst md.
  destruct (LocatedLive.observe _ _ _ _ _ (SelectLiveness.needed_layout _ Valid Plain Reads) Valid Inv)
    as [[[_ [Locals _]] [Parents [Memory _]]] Done].
  rewrite Empty in Parents. inversion Parents.
  destruct (ConvertedResult.read w K m ro c t o (site_result site) Kind Caller
    (ProviderResult.payload c v drop g h w K m ro o Kind Packet Words Pin)) as (out & Cell & Typed).
  exists l,o. split; [apply rt_refl|]. split; [exact Final|]. split; [exact Exit|].
  split; [exact Account|]. exists out,ys,conv,fr,fuel,ir,K,ro,arr. split; [exact Conv|]. split.
  { rewrite (ConvertedResult.conv_words_spec _ _ _ _ _ _ Conv).
    refine (ConvertedResult.cell_delivers _ _ _ _ _ _ _ _ _ Kind _ Cell).
    destruct (Abi.result_ret _) as [k| | |] eqn:T in Caller |- *; try destruct k; try discriminate; cbn; auto 6. }
  split; [exact Start|]. split; [exact Neg|]. split; [exact Steps|]. split; [congruence|].
  split; [now apply Done|]. split; [exact Exit|]. rewrite Locals,Memory,NoLocal.
  split; [reflexivity|]. split; [intros n b Bad; contradiction|].
  split; [exact (ProviderResult.registers c v drop g h Low Gap Saved Top)|]. split; [exact Links|].
  split; [exact Cell|]. split; [exact (project_heap _ _ _ _ _ _ _ _ Heap)|]. split; [exact Lock|]. split.
  - intros x X. apply Back. apply (BufferEntry.buffer_loan _ Label) in X. destruct X as [X|X]; [left|now right].
    unfold PacketRoot.stack_end. destruct (PacketRoot.adapter c); lia.
  - exact (conj Limit (conj Slots (conj (outside_at _ _ _ _ _ _ _ _ Heap) (conj Fit Typed)))).
Qed.
