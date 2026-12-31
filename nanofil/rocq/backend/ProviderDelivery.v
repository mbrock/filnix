(** The body and its [[fast-generic-convention|adapter]] return together. The same execution
    supplies the IR result, the packet read by the sender and the
    account of all allocations since the call. This proof uses the
    ordinary entry, where the named arguments already have the right
    widths. It does not cover a variadic entry with a converted packet. *)
From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome Amd64Procedure Amd64File
  Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated SelectRep SelectTerms SelectStack SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectMap SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety
  SelectFile SelectAdapterExit SelectRelease.
From Backend Require SelectInv SelectFileExit PacketRoot Ledger ProviderResult.
Import ListNotations.
Local Open Scope Z_scope.

Definition result E w ge c why v o m := PacketRoot.result E w ge c why v o m /\
  (forall k, why = Returned k -> Ledger.account w (call_memory c) m).

Theorem deliver E w md ge c l v drop o K ro arr g h :
  let s := call_machine c in let r := fn_ret (call_function c) in let m := lc_mem l in
  let t := SelectAdapterExit.restored c r (released drop g v) s true h in
  PacketRoot.Generic.ready w md c -> SelectInv.program_ok md ge -> open_reached E md ge c l ->
  lc_callers l = [] -> lf_locals (lc_frame l) = [] -> lfinal ge (layout_of md) l o ->
  same_exit (Returned (caller_pc s)) o -> objects_fit (m_regions m) -> SelectFileExit.packet r o ->
  0 <= drop -> stack v + drop = stack s - 24 ->
  (forall x, In x [RBP;R14;R15] -> get_reg S64 x v = get_reg S64 x s) -> top_link s v = top_link s s ->
  exit_registers K ro m (Returned (caller_pc s)) v o ->
  (forall p, o = Ret (WPtr p) -> home_lower w K m ro t (get_reg S64 RCX v) (ptr_cap p)) ->
  retained_on w md c l t K ro arr -> SelectInv.callers_linked w s s t ->
  lock_state w (bytes t) (tls s) = SelectRuntime.released -> PacketRoot.backed c t ->
  word_at t (tls s) = limit s -> context_slots w s K m t (stack t) -> Ledger.account w (call_memory c) m ->
  finished (result E w ge) ge (layout_of md) c l (Procedure (Returned (caller_pc s))) t.
Proof.
  intros s r m t Ready (Valid & Plain & Reads & Env) (fuel & init & first & Neg & Start & Run)
    Empty NoLocal Final Exit Fit Packet Low Gap Saved Top Words Pin Heap Links Lock Back Limit Slots Account.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (Member & Adapter & _ & Kind & _).
  destruct (open_allocated_sound E _ Valid Plain Reads _ _ _ _ _ _ _ (proj1 Env)
    Member Start l Run) as (ir & Steps & [[_ [Locals _]] [Parents [Memory _]]] & Done).
  rewrite Empty in Parents. inversion Parents. destruct Start as (fr & st & Start & Load & -> & _).
  exists l,o. split; [apply rt_refl|]. split; [exact Final|]. split; [exact Exit|].
  split; [|exact (fun _ _ => Account)]. unfold PacketRoot.result. rewrite Adapter.
  split; [|exact (conj Fit Packet)]. exists fr,fuel,ir,K,ro,arr.
  split; [exact Start|]. split; [exact Neg|]. split; [exact Steps|]. split; [congruence|].
  split; [now apply Done|]. split; [exact Exit|]. rewrite Locals,Memory,NoLocal.
  split; [reflexivity|]. split; [intros n b Bad; contradiction|]. split; [reflexivity|].
  split; [exact (ProviderResult.registers c v drop g h Low Gap Saved Top)|]. split; [exact Links|].
  split; [exact (ProviderResult.payload c v drop g h w K m ro o Kind Packet Words Pin)|].
  split; [exact (project_heap _ _ _ _ _ _ _ _ Heap)|]. split; [exact Lock|]. split; [exact Back|].
  exact (conj Limit (conj Slots (outside_at _ _ _ _ _ _ _ _ Heap))).
Qed.
Print Assumptions deliver.
