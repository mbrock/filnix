(** A conditional branch can enter a [[poll]] after it has consumed
    the branch instruction. The public IR path has already advanced
    even though the machine has not reached its next cut. *)
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64Labels Amd64Poll Amd64LoopGuard
  Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines Amd64Compiled Amd64File Located LocatedAllocation
  Gimso SelectRep SelectStack SelectFile SelectLayout SelectEdges SelectCopy SelectJump SelectReturn SelectDriver SelectInv SelectWindows
  SelectRetained SelectRuntime SelectRuntimePoll SelectPoll SelectPollStep SelectPollDemand
  SelectPollRoots SelectPollPath SelectLiveness SelectMap SelectMapHelper SelectMapPoll SelectMapLocal SelectFragment SelectRouting.
From Backend Require SelectLocalJump RootKind RootCut PacketRoot BufferedOrigin ImageOrigin OpenLocated Ledger AdapterExit BufferEntry.
From Backend Require RootPollWindow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Loop.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (mode : routing a).
Let lo := layout_of md.
Let sites := RootKind.support w md os a mode.
Let result := AdapterExit.checked E w ge.
Definition poll := forall x c inner s u pc p tag dst st locals cs point m fuel
  (post : function_call -> lconfig -> nat -> machine -> Prop),
  let f := fn x in let rc := context x in let pl := lowered x in
  let curr := mkLConfig (mkLFrame f st locals None point) cs m fuel in
  PacketRoot.adapter c = true -> balance w true c (lc_frame curr) cs m ->
  program_ok md ge -> honest w rt ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> listing os (index x) f pl rc -> accepts_edge x p dst tag = true ->
  (forall j d, slot (rc_cx rc) KThread = Some d ->
    label_pc (output_lines os) (block_label (rc_cx rc) dst) = Some j ->
    RootPollWindow.interval_by (OutsideStep:=E) (result:=result) os md a ge mode rc p tag dst j c post pc) ->
  (forall which, In which ["c";"n"] -> exists addr,
    symbol_address rt (origin_label (cx_name (rc_cx rc)) which) = Some addr /\ 0 <= addr < size_modulus S64) ->
  fuel < 0 -> (local_objects f = [] -> locals = []) -> (forall b, point <> Enter b None) ->
  local_path ge lo [] curr (enter_at f st locals cs p (Poll dst) m fuel) ->
  ImageOrigin.facts w md c -> returns_outside a c /\ sites c -> (exists entry, label_pc (output_lines os) (call_label c) = Some entry) ->
  reached md ge c curr -> LocatedReplay.replay md ge c curr -> reaches mode c pc u ->
  ImageOrigin.backed c u -> RootKind.anchor w md os a c inner u -> active_frame w md os a inner s curr u ->
  resident w md c curr u -> SelectLocalState.live w md c curr u -> pending_locals curr = [] ->
  SelectLocalJump.clear f dst -> OpenLocated.open_reached E md ge c curr -> Ledger.account w (call_memory c) m ->
  (forall next j v, (exists y, SelectDriver.site os md y next j) -> RootCut.current w md os a ge true sites [] c inner next j v ->
    OpenLocated.open_reached E md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> post c next j v) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) post c false curr pc u.
End Loop.
From Backend Require Import SelectLocalKeep SelectLocalPrefix SelectLocalState SelectMoves SelectTerms SelectFlow SelectEdgeState SelectPhiBindings.
Lemma cross w md os {rt} (a : addresses rt (output_lines os)) c inner s l u next v :
  active_frame w md os a inner s l u -> live w md c l u ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  lc_mem next = lc_mem l -> lc_callers next = lc_callers l -> lf_fn (lc_frame next) = lf_fn (lc_frame l) ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (once (lf_fn (lc_frame l)) = true -> pending_locals next = pending_locals l) ->
  (forall pl rc, let f := lf_fn (lc_frame l) in Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc -> local_words rc (allocated_placement f pl rc) s u v) ->
  SelectRep.active md s next v -> live w md c next v.
Proof.
  intros State Old A B Mem CS Fn Local Later Words After.
  destruct (local_objects (lf_fn (lc_frame l))) eqn:E.
  { unfold live. rewrite Fn,E. contradiction. }
  destruct (Old ltac:(rewrite E; discriminate)) as (_ & _ & Body).
  eapply carry; [exact Old|exact Fn|exact CS|exact Local|exact A|exact B| |now rewrite Mem|
    exact (active_base _ _ _ _ (here _ _ _ _ _ _ _ _ State))|exact (active_base _ _ _ _ After)|].
  - apply Later. destruct (lf_at (lc_frame l)) as [|b [pred|]|]; try exact (proj1 Body). now elim (A b).
  - intros pl rc f Plan Ctx x n Check. rewrite Mem.
    exact (kept_binding _ _ _ _ _ _ _ _ _ _ Check (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) (Words _ _ Plan Ctx)).
Qed.
