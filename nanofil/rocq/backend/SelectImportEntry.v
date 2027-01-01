(** A function in another file must find its arguments in the registers
    and stack slots it expects. Each pointer takes two words, one for
    the address and one for its [[capability]]. We also show where the
    collector can find the pointers that the caller saved. *)

From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditWorld Amd64AuditCompiler Amd64Survives Located LocatedAllocation Gimso
  SelectRep SelectStack SelectInstall SelectHomes SelectPacket SelectCall SelectDriver SelectRuntime
  SelectRetained SelectLiveness SelectEntry SelectInv SelectFramed SelectProjection SelectContext SelectFramedSafety
  OpenIR OpenLocated OpenReplay SelectImport SelectImportRoots SelectImportPacket SelectWire.
From Backend Require LocatedMemory SelectCrossMap SelectMixed SelectMixedWire.
Import ListNotations.
Local Open Scope Z_scope.

Lemma open_bytes w md ge c l : program_ok md ge -> ready w md c -> open_reached LinkedIR.E_boundary md ge c l ->
  LocatedMemory.canonical_memory (lc_mem l).
Proof.
  intros (V & Plain & Reads & Env) Ready Reach.
  destruct (open_reached_live _ _ _ _ _ _ V Plain Reads Env Ready Reach) as (state & Inv & _ & fr & fuel & _ & Steps).
  assert (Eq : lc_mem l = c_mem state) by (now destruct Inv). rewrite Eq.
  pose proof (initial_bytes _ _ _ Ready) as Bytes. destruct Env as [_ Env].
  change (LocatedMemory.canonical_memory (c_mem (mkConfig fr [] (call_memory c) fuel))) in Bytes.
  clear -Steps Bytes Env. induction Steps; [|exact Bytes|auto]. destruct H.
  - eapply LocatedMemory.memory_step; eassumption.
  - exact (LinkedIR.bytes_ok _ _ _ _ H1).
Qed.

Definition import_context md c l site b k child links K ro arrays :=
  let base := call_machine c in
  Context base (lent c) k links (local_projection md (waiting_calls l site) links (lc_mem l) base child) K ro arrays (args_of (callee b)).

Theorem admit_import w md {rt code} (a : addresses rt code) ge table c l site b pc u entry links K ro arrays
    rc parent before xs zs :
  let base := call_machine c in let k := address_of a (S pc) in let m := lc_mem l in
  let inner := SelectImport.invoke b xs m u k in let child := call_machine inner in
  let F := import_context md c l site b k child links K ro arrays in
  let lf := lc_frame l in let pm := lo_place (layout_of md) (lf_fn lf) in
  program_ok md ge -> ready w md c -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  resolved w rt a ge table site b u -> nth_error code pc = Some fast_line ->
  (exists out, nth_error code (S pc) = Some (ins0 "jmp"%string [sym out])) ->
  SelectMixed.mixed rc parent before (view pm (lf_store lf)) (home_lower w K m ro child) (site_args site) xs zs ->
  SelectMixedWire.packet (Abi.fast_args (site_args site)) zs child (stack child+8) ->
  stack child + 8 + import_pop (site_args site) <= stack entry - 24 ->
  limit child <= stack child + 2 * import_pop (site_args site) + import_alloc (site_args site) + 40 ->
  limit child - stack_slack + 8 <= stack child -> stack child mod 16 = 8 -> backed c child ->
  limit child = limit base -> tls child = tls base ->
  retained_on w md c l child K ro arrays -> lock_state w (bytes child) (tls base) = released ->
  chain md base (waiting_calls l site) entry child links -> top_link base child = top_link entry entry ->
  Forall2 (waiting w md K m ro child) (waiting_calls l site) links ->
  waiting_arrays w md K m ro child (waiting_calls l site) links ->
  callers_linked w base child child -> registered w child links (saved F) ->
  SelectFramedSafety.context_slots w base K m child (stack child+8) ->
  SelectCrossMap.provenance w md c F inner -> offered w rt a ge table md c site b xs m pc u F.
Proof.
  intros base k m inner child F lf pm Program Ready Reach Replay Resolved Here Jump Given Packet Fits Depth Low Align Back
    Limit TLS Heap Lock Chain Top All Aux Linked Trace Scan Origin.
  pose proof Resolved as (_ & _ & _ & _ & _ & _ & Fixed & _ & Params & _).
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as Hi.
  assert (Range : (S pc < length code)%nat) by (apply nth_error_Some; destruct Jump as [out ->]; discriminate).
  destruct (import_inputs _ _ _ _ _ _ _ _ _ Given Params) as [Pop Slots].
  split; [exact Resolved|]. split; [exact Here|]. split; [exact Jump|]. split; [reflexivity|].
  split; [exact Depth|]. split; [reflexivity|].
  split; [exact (conj Linked (conj Trace (conj (fun _ H => H) Scan)))|].
  split; [|exact Origin].
  split; [now apply saved_address|]. split; [exact Low|]. split; [exact Align|]. split; [exact Back|].
  split.
  { right. intros i Stack. change (In (LocStack i) (inputs (callee b))) in Stack.
    specialize (Slots i Stack). change (limit child - stack_slack <= stack child + 8 + 8*i /\ stack child + 16 + 8*i <= stack base). lia. }
  split; [exact Limit|]. split; [exact TLS|]. split; [change (stack child <= stack base); lia|].
  split; [exact (project_heap _ _ _ _ _ _ _ _ Heap)|]. split; [rewrite <- TLS in Lock; exact Lock|]. split.
  { pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. rewrite <- Top in Prefix. exact Prefix. }
  split; [intros x cap [Slot|Slot]; [exact (proj2 (projected_words _ _ _ _ _ _ _ _ _ _ Chain All x cap Slot))|
    exact (projected_aux _ _ _ _ _ _ _ _ Aux x cap Slot)]|].
  split.
  { intros x Private. change (stack child + 8 <= x < stack base + 8) in Private.
    assert (Space : reserved base x) by (left; lia).
    split.
    { destruct (shadows_at _ _ _ _ _ _ _ _ Heap) as (_ & _ & _ & _ & Away).
      intro Word. apply (Away x Word). now apply protect_reserved. }
    intros p obj Keep Found.
    destruct (protected_at _ _ _ _ _ _ _ _ Heap x (protect_reserved _ _ _ _ _ _ _ Space) p obj Keep Found)
      as [Away Separate]. split; [lia|exact Separate]. }
  split; [exact (open_bytes _ _ _ _ _ Program Ready Reach)|]. split; [exact (proj1 Replay)|].
  split; [exact (proj1 (proj2 Replay))|]. split; [exact (SelectMixed.sent _ _ _ _ _ _ _ _ _ Given Params)|].
  set (env := Amd64AuditWorld.World child m ro (fun _ => CNone)).
  exact (import_received _ _ _ _ _ _ _ _ _ env Given Params Packet).
Qed.
