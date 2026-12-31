(** A [[getter]] can run the collector before it returns a pointer.
    The caller supplies its own stack map because the getter does
    not add a link to the chain of frames. *)

From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64GetterLayout Amd64GetterCache Amd64GetterCold
  Amd64Checks Amd64NativeHeap Amd64File Amd64AuditDecode Amd64LoopGuard Amd64AuditTransfer
  Amd64AuditRegisters Amd64Labels Amd64AuditCompiler Amd64Compiled Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectFile SelectFragment SelectReturn SelectCall
  SelectDriver SelectStack SelectGetter SelectHelper SelectCold SelectGetterCall SelectGetterFrame
  SelectInv SelectCopy SelectRuntimePoll SelectCollect SelectPoll SelectFunctionGet SelectGetterForm SelectMap SelectMapHelper SelectMoves.
From Backend Require SelectTrace SelectPollFrame SelectSuspended SelectAuxGetter SelectAuxKeep SelectAuxOrigin SelectMapActive SelectMapOrigin SelectMapStack.
From Backend Require Import SelectRouting.
From Backend Require SelectAtomicFrame SelectAlias SelectWeak SelectImportSegment SelectRun OpenLocated.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require RootSaved PacketRoot RootScan ProviderRoot ColdOrigin.
From Backend Require RootCollect.

Theorem scan w md os {rt} (a : addresses rt (output_lines os)) c inner s l u (K : tracked) ro arrays pl rc :
  let outer := call_machine c in let f := lf_fn (lc_frame l) in let m := lc_mem l in
  let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let small := scanned w K u (passed u) m in
  validated md -> plain_module md -> no_dropped_reads md -> honest w rt ->
  RootSaved.setup w md c inner -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a inner s l u ->
  PacketRoot.backed c u -> retained_on w md c l u K ro arrays -> mapped_slots w outer K m u ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  lock_state w (bytes u) (tls outer) = released -> tls u = tls s ->
  symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (reg64_at u RSI) ->
  passed u = reg64_at u RSI /\ limit outer <= stack u <= stack s /\ stack u mod 16 = 0 /\ protected pm rc s u /\ top u <> 0 /\
  top u + 16 <= stack s /\ retained_on w md c l u small ro arrays /\
  demands w md small m ro u (lc_frame l) (get_reg S64 RBP u) [] /\
  suspended_demands w md c l u small ro /\ entry_roots w c l small u /\ mapped_slots w outer small m u /\
  ((forall b, lf_at (lc_frame l) <> Enter b None) -> SelectLocalState.live w md c l u ->
    local_roots w md c l u K ro -> local_roots w md c l u small ro).
Proof.
  intros outer f m sy pm small Valid Plain Reads H Setup Fn Plan Ctx Check State Map Heap Scanned Live Wait Free TLS Symbol.
  pose proof (RootSaved.ready _ _ _ _ Setup) as Ready.
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Setup)) as Below.
  destruct (RootSaved.root _ _ _ _ Setup) as (_ & (_ & _ & _ & _ & T & Lim & Top & _) & _).
  destruct (RootSaved.limits _ _ _ _ Setup) as (_ & Apart & _).
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  fold sy f in P,C. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  fold outer in Below,T,Lim,Top,Apart.
  destruct (SelectPollFrame.slow_frame_by outer pm rc s _ u Apart
    (fun p => RootScan.stack_word _ _ _ outer p Ready ltac:(intros x X; reflexivity))
    Check Area Body ltac:(lia) ltac:(lia) ltac:(lia) (entry_aligned _ _ _ _ _ _ _ _ State) TLS)
    as (Range & Align & Protect & NZ & _ & _ & End & _).
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Check; rewrite !andb_true_iff in Check; tauto).
  assert (Saved : top (call_machine inner) = top outer).
  { change (top_link (call_machine inner) (call_machine inner) = top_link outer outer). unfold top_link. now rewrite T. }
  assert (Same : forall R, suspended_demands w md c l u R ro <-> suspended_demands w md inner l u R ro).
  { intro R. unfold suspended_demands. cbv zeta. fold outer. unfold top_link in *. now rewrite T,Top. }
  apply Same in Wait.
  pose proof (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents Wait) as All.
  assert (Passed : passed u = reg64_at u RSI).
  { pose proof (RootScan.origins _ _ _ Ready) as Tables.
    destruct (proj1 Tables f Fn "c" ltac:(now left)) as (o & info & InTable & _).
    pose proof (proj1 (linked_origins _ _ H _ _ _ _ InTable)) as Addr.
    rewrite Symbol in Addr. injection Addr as <-. unfold passed.
    assert (Listed : listed w (reg64_at u RSI) info) by (exists (Some (name_text (fn_name f),"c")); exact InTable).
    pose proof (proj1 (proj1 (proj2 Tables) _ _ Listed)) as Nonzero.
    apply Z.eqb_neq in Nonzero. now rewrite Nonzero. }
  assert (Frozen : forall i, pins (registered_frame w) i -> frozen (private (registered_frame w)) outer (addr i)).
  { destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & plan & ctx & k & flags & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Pins & _)).
    intros i Pin. exact (proj1 (Pins i Pin)). }
  destruct (collect_frame_by w md rt c inner l s u ls (passed u) "c" pl rc K ro arrays (lf_store (lc_frame l))
    Valid Plain Reads Preserve H Frozen (RootScan.frozen_handles _ _ _ Ready)
    ltac:(intros p Low Up; apply (RootScan.stack_word _ _ _ u p Ready Map); fold outer; lia)
    T Saved Chain Parents ltac:(lia) TLS NZ Fn Plan Ctx Framed Body ltac:(right;now left) ltac:(now rewrite Passed)
    Heap Live (proj2 (proj2 Scanned)) All) as (Kept & Roots & Now & Older).
  split; [exact Passed|]. split; [exact Range|]. split; [exact Align|]. split; [exact Protect|]. split; [exact NZ|]. split; [lia|].
  split; [exact Kept|]. split; [exact Now|]. split.
  - apply Same. exact (waiting_intro _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Older).
  - exact (RootCollect.entry _ _ _ a c inner s l u K ro arrays pl rc Valid H Setup Fn Plan Ctx Check State Map Heap Scanned Free TLS Symbol (proj1 Range) NZ ltac:(lia) Roots).
Qed.
