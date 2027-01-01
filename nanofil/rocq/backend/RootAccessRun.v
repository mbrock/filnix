(** The machine evaluates a pointer and checks it before it touches
    the payload. A failed [[check]] stops in the shared reporter.
    A successful check leaves the address in RAX for the access. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64NativeHeap Amd64Checks Amd64Guarded Amd64AllocatedHome Located LocatedAllocation
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment SelectFootprint Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Survives Amd64Labels Amd64AuditCompiler
  Amd64EmitListing SelectLayout SelectDriver SelectWindows SelectReport SelectGuard
  SelectAccessSetup SelectMoves SelectLet SelectHalf SelectSpill SelectALU.
From Backend Require SelectPair Amd64LoopAttempt.
From Backend Require Amd64NativeReuseSetup SelectPanic SelectReturn SelectStack SelectInv LocatedNeed.
From Backend Require Import SelectRouting SelectAccessRun RootReport.
From Backend Require RootLoan PacketTransfer BufferEntry.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
(** The failure path writes the link after the check has used its
    scratch registers. The frame and the pointer's [[lower]] must
    still describe the same call at that point. *)
Definition report_ready w md c rc entry u K m ro off cap :=
  (preservation w md c /\ (0 <= limit (call_machine c) - stack_slack)%Z) /\ tls entry = tls (call_machine c) /\ SelectReturn.exit_area rc entry u /\
  (exists pm st, body pm rc entry st u) /\
  SelectRuntime.home_lower w K m ro u (SelectRuntime.word_at u (get_reg S64 RBP u-off)) cap.

Lemma report_at w md os {rt} (a : addresses rt (output_lines os)) c inner entry first u K m ro fr p ptr off pl rc pm st :
  (preservation w md c /\ (0 <= limit (call_machine c) - stack_slack)%Z) -> tls (call_machine inner) = tls (call_machine c) -> SelectInv.active_frame w md os a inner entry first u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame first)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame first)) pl = Some rc -> body pm rc entry st u ->
  demands w md K m ro u fr (get_reg S64 RBP u) [] -> In (p,P) (function_temps (lf_fn fr)) ->
  In p (next_uses (lf_at fr)) ->
  let placement := lo_place (layout_of md) (lf_fn fr) in
  read_temp placement (lf_store fr) p P = Some (WPtr ptr) -> pm_lower placement p = HSlot off ->
  report_ready w md c rc entry u K m ro off (ptr_cap ptr).
Proof.
  intros Ready Same Active Plan Ctx Body Roots Member Use placement Bits Slot.
  destruct (SelectInv.suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & _).
  destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS).
  split; [exact Ready|]. split; [now rewrite TLS|]. split; [exact (SelectInv.area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)|].
  split; [now exists pm,st|]. exact (Roots p ptr Member (LocatedNeed.operand _ _ _ Use) ltac:(simpl; tauto) Bits off Slot).
Qed.

Lemma checked_until_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : RootReport.accepts result) os md x {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge lo rep
    w c entry first l u K ro arrays p donor base off delta amount cap side n r al pc tail (stop : nat -> bool) :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectPanic.link_ok (context x) = true ->
  In (mkKind n (rights_write r) al) (access_check_kinds (pl_blocks (lowered x))) ->
  let rc := context x in let cut := cuts os md in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo stop rep c in
  let addr := raw_address base amount in
  let lw := read_at S64 (bytes u) (get_reg S64 RBP u - off) in
  let lines := checked_lines_from rc p donor delta side n r al tail in
  let answer := access_res (lc_mem l) addr cap n r al in
  report_ready w md c rc entry u K (lc_mem l) ro off cap ->
  retained_on w md c l u K ro arrays -> lower_on K (lc_mem l) ro u lw cap -> linked_lower rt ro lw cap ->
  address_run a c lo first u rc p delta addr ->
  slot (rc_cx rc) (KLower (KTmp donor)) = Some off -> slot_access rc c entry (lc_mem first) u off S64 Read ->
  lreachable ge lo first l ->
  (match side with None => True | Some bd => half_agrees bd (lc_mem l) addr n cap r al end) ->
  supported_check n al -> placed_at (output_lines os) pc lines ->
  (forall j, pc < j < pc + List.length lines -> cut j = false) ->
  (forall j, pc < j -> j + List.length tail < pc + List.length lines -> stop j = false) ->
  (forall why, answer = Some (RTrap why) -> stop = cut) ->
  (forall why, answer = Some (RTrap why) -> exists last, lreachable ge lo l last /\
    lc_mem last = lc_mem l /\ lfinal ge lo last (Semantics.Trap why) /\
    forall lower, guard_operand lo last lower cap) ->
  (forall j t, answer = Some ok -> placed_at (output_lines os) j tail ->
    j + List.length tail = pc + List.length lines -> bytes t = bytes u -> mapped t = mapped u ->
    get_reg S64 RAX t = addr -> get_reg S64 RCX t = lw ->
    (forall pm s st, body pm rc s st u -> body pm rc s st t) ->
    (reaches mode c pc u -> reaches mode c j t) ->
    (tail <> [] -> cut j = false) -> run (stop j) l j t) ->
  run false first pc u.
Proof.
  intros Built Unique X Frame Kind rc cut run addr lw lines answer Report H Root Link Move Slot Access Start Evidence N Here Inside PrefixOpen Normal Fail Pass.
  set (guard := guard_lines (rc_cx rc) side n r al).
  assert (Trace : trace a c lo first (address_lines rc p delta) u (delivered u RAX addr)).
  { destruct delta; [exact Move|now apply address_trace]. }
  assert (Len : List.length lines = List.length (address_lines rc p delta) +
    (List.length (rlower_load rc (Tmp donor) "rcx"%string) + (List.length guard + List.length tail))).
  { unfold lines,checked_lines_from. now rewrite !length_app. }
  assert (Pos : 0 < List.length guard) by (destruct side as [[]|]; apply Nat.lt_0_succ).
  unfold lines,checked_lines_from in Here. destruct (Amd64NativeReuseSetup.placed_split _ _ _ _ Here) as [Prefix More].
  refine (SelectPair.run_trace_from_by a mode ge lo stop rep c first pc u _ _ (address_stays a mode rc p delta) Trace Prefix _ _).
  { intros j Bounds. apply PrefixOpen; lia. }
  intros mid [Unchanged Value] ReachMid. pose proof Unchanged as (BytesMid & MapMid & Reg).
  pose proof (Reg RBP (or_introl eq_refl) ltac:(discriminate)) as BP.
  pose proof (slot_access_after _ _ _ _ _ mid _ _ _ Access BytesMid MapMid BP) as Later.
  destruct (lower_move a c lo first entry rc donor off mid Slot Later) as (op & suf & args & Line & Allow & Step).
  pose proof (lower_stays a mode rc (Tmp donor) "rcx"%string) as Local. rewrite Line in Local. specialize (Local _ (or_introl eq_refl) mid).
  rewrite Line in More,Len. cbn [app List.length] in More,Len.
  destruct (Amd64LoopAttempt.placed_tail _ _ _ _ More) as [At Placed].
  destruct (guard_site ge lo first l w md c u K ro arrays addr cap n r al Start H Fail)
    as (site & Path & Mem & Heap & Operand & Success & Final).
  eapply routed_line; [exact At|exact Local|exact Allow|]. intro h. rewrite Step. exists site. split; [exact Path|].
  rewrite PrefixOpen by lia. rewrite BytesMid,BP in Step |- *.
  set (v := set_reg S64 RCX lw mid).
  assert (Setup : reaches mode c pc u -> reaches mode c (S (pc + List.length (address_lines rc p delta))) v).
  { intro Reach. eapply reach_step; [exact (ReachMid Reach)|exact At|exact Local|exact (Step h _)]. }
  assert (A : get_reg S64 RAX v = addr) by (unfold v; now rewrite get_set_reg_other by discriminate).
  assert (B : get_reg S64 RCX v = lw) by (unfold v; rewrite get_set_reg_same by easy; apply wrap_small,read_at_range).
  destruct (Amd64NativeReuseSetup.placed_split _ _ _ _ Placed) as [Guard Payload].
  rewrite <- B in Root,Link. unfold answer in Pass,Normal. rewrite <- A in Pass,Success,Final,Normal,Evidence.
  rewrite <- Mem in Root,Evidence,Final,Normal.
  refine (guard_segment_by a c lo site mode ge stop rep w md u K ro arrays v cap (rc_cx rc) side n r al _
    Heap BytesMid MapMid Root Link (Operand _) N Evidence Guard _ _ _).
  - intros j Bounds. fold guard in Bounds. apply PrefixOpen; lia.
  - intros t Keep Ok Checked. rewrite Mem in Ok. rewrite (Success Ok). fold guard.
    pose proof Keep as (Bytes & Map & Regs).
    apply Pass; [exact Ok|exact Payload|lia|exact (eq_trans Bytes BytesMid)|exact (eq_trans Map MapMid)| | | | |].
    + unfold get_reg in *. now rewrite Regs by discriminate.
    + unfold get_reg in *. now rewrite Regs by discriminate.
    + intros pm s st Body. apply (checked_body _ _ _ _ _ _ Keep).
      apply scratch_body; [eapply preserve_body; eassumption|auto].
    + intro Reach. exact (Checked (Setup Reach)).
    + intro Nonempty. apply Inside. assert (0 < List.length tail) by (destruct tail; [contradiction|cbn; lia]). lia.
  - intros t why Keep Bad. specialize (Final why Bad).
    rewrite (Normal why Bad).
    destruct Report as (Ready & TLS & Area & (pm & st & Body) & Home).
    assert (State : body pm rc entry st t).
    { apply (checked_body _ _ _ _ _ _ Keep). apply scratch_body; [eapply preserve_body; eassumption|auto]. }
    destruct Keep as (Bytes & Map & Regs).
    assert (Same : forall r, r <> RDX -> get_reg S64 r t = get_reg S64 r v).
    { intros z Ne. unfold get_reg. now rewrite Regs. }
    refine (failure_segment_by Failure os md x a mode ge lo rep w c site site u t K ro arrays cap n r al why entry
      Built Unique X Frame Kind Ready (proj1 (proj1 Access)) TLS (body_frame _ _ _ _ _ State) _ Heap
      (eq_trans Map MapMid) (eq_trans Bytes BytesMid) _ N _ (rt_refl _ _ _) eq_refl Final).
    + destruct Area as [? ? ? ? ? ? Mapped ? ?]. constructor; try assumption.
      intros y Y. unfold accessible. rewrite (eq_trans Map MapMid). now apply Mapped.
    + rewrite Same by discriminate. rewrite B,Mem. exact Home.
    + rewrite Same by discriminate. exact Bad.
Qed.

Theorem checked_segment_from {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : RootReport.accepts result) os md x {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge lo rep
    w c entry first l u K ro arrays p donor base off delta amount cap side n r al pc tail :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectPanic.link_ok (context x) = true ->
  In (mkKind n (rights_write r) al) (access_check_kinds (pl_blocks (lowered x))) ->
  let rc := context x in let cut := cuts os md in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let addr := raw_address base amount in
  let lw := read_at S64 (bytes u) (get_reg S64 RBP u - off) in
  let lines := checked_lines_from rc p donor delta side n r al tail in
  let answer := access_res (lc_mem l) addr cap n r al in
  report_ready w md c rc entry u K (lc_mem l) ro off cap ->
  retained_on w md c l u K ro arrays -> lower_on K (lc_mem l) ro u lw cap -> linked_lower rt ro lw cap ->
  address_run a c lo first u rc p delta addr ->
  slot (rc_cx rc) (KLower (KTmp donor)) = Some off -> slot_access rc c entry (lc_mem first) u off S64 Read ->
  lreachable ge lo first l ->
  (match side with None => True | Some bd => half_agrees bd (lc_mem l) addr n cap r al end) ->
  supported_check n al -> placed_at (output_lines os) pc lines ->
  (forall j, pc < j < pc + List.length lines -> cut j = false) ->
  (forall why, answer = Some (RTrap why) -> exists last, lreachable ge lo l last /\
    lc_mem last = lc_mem l /\ lfinal ge lo last (Semantics.Trap why) /\
    forall lower, guard_operand lo last lower cap) ->
  (forall j t, answer = Some ok -> placed_at (output_lines os) j tail ->
    j + List.length tail = pc + List.length lines -> bytes t = bytes u -> mapped t = mapped u ->
    get_reg S64 RAX t = addr -> get_reg S64 RCX t = lw ->
    (forall pm s st, body pm rc s st u -> body pm rc s st t) ->
    (reaches mode c pc u -> reaches mode c j t) ->
    (tail <> [] -> cut j = false) -> run (cut j) l j t) ->
  run false first pc u.
Proof.
  intros Built Unique X Frame Kind rc cut run addr lw lines answer Report H Root Link Move Slot Access Start Evidence N Here Inside Fail Pass.
  refine (checked_until_by Failure os md x a mode ge lo rep w c entry first l u K ro arrays p donor base off delta amount cap side n r al pc tail cut
    Built Unique X Frame Kind Report H Root Link Move Slot Access Start Evidence N Here Inside _ _ Fail Pass).
  - intros. apply Inside. unfold lines,rc. lia.
  - reflexivity.
Qed.

Theorem checked_segment_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : RootReport.accepts result) os md x {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge lo rep
    w c entry first l u K ro arrays p base off delta amount cap side n r al pc tail :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectPanic.link_ok (context x) = true ->
  In (mkKind n (rights_write r) al) (access_check_kinds (pl_blocks (lowered x))) ->
  let rc := context x in let cut := cuts os md in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c in
  let addr := raw_address base amount in
  let lw := read_at S64 (bytes u) (get_reg S64 RBP u - off) in
  let lines := checked_lines rc p delta side n r al tail in
  let answer := access_res (lc_mem l) addr cap n r al in
  report_ready w md c rc entry u K (lc_mem l) ro off cap ->
  retained_on w md c l u K ro arrays -> lower_on K (lc_mem l) ro u lw cap -> linked_lower rt ro lw cap ->
  address_run a c lo first u rc p delta addr ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some off -> slot_access rc c entry (lc_mem first) u off S64 Read ->
  lreachable ge lo first l ->
  (match side with None => True | Some bd => half_agrees bd (lc_mem l) addr n cap r al end) ->
  supported_check n al -> placed_at (output_lines os) pc lines ->
  (forall j, pc < j < pc + List.length lines -> cut j = false) ->
  (forall why, answer = Some (RTrap why) -> exists last, lreachable ge lo l last /\
    lc_mem last = lc_mem l /\ lfinal ge lo last (Semantics.Trap why) /\
    forall lower, guard_operand lo last lower cap) ->
  (forall j t, answer = Some ok -> placed_at (output_lines os) j tail ->
    j + List.length tail = pc + List.length lines -> bytes t = bytes u -> mapped t = mapped u ->
    get_reg S64 RAX t = addr -> get_reg S64 RCX t = lw ->
    (forall pm s st, body pm rc s st u -> body pm rc s st t) ->
    (reaches mode c pc u -> reaches mode c j t) ->
    (tail <> [] -> cut j = false) -> run (cut j) l j t) ->
  run false first pc u.
Proof.
  exact (@checked_segment_from OutsideStep result Failure os md x rt a mode ge lo rep w c entry first l u K ro arrays p p base off delta amount cap side n r al pc tail).
Qed.

(** A successful [[check]] can lead straight to a runtime call. We
    stop the physical stack loan at the first payload instruction so
    that the helper can use the public caller’s path. A failed check
    keeps the original cuts all the way through the reporter. *)
Theorem checked_prefix_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : RootReport.accepts result) os md x {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge lo rep
    w c entry first l u K ro arrays p base off delta amount cap side n r al pc tail :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectPanic.link_ok (context x) = true ->
  In (mkKind n (rights_write r) al) (access_check_kinds (pl_blocks (lowered x))) ->
  let rc := context x in let cut := cuts os md in
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rep c in
  let addr := raw_address base amount in
  let lw := read_at S64 (bytes u) (get_reg S64 RBP u - off) in
  let lines := checked_lines rc p delta side n r al tail in
  let answer := access_res (lc_mem l) addr cap n r al in
  report_ready w md (PacketTransfer.physical c) rc entry u K (lc_mem l) ro off cap ->
  retained_on w md (PacketTransfer.physical c) l u K ro arrays -> lower_on K (lc_mem l) ro u lw cap -> linked_lower rt ro lw cap ->
  address_run a (PacketTransfer.physical c) lo first u rc p delta addr ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some off -> slot_access rc (PacketTransfer.physical c) entry (lc_mem first) u off S64 Read ->
  lreachable ge lo first l ->
  (match side with None => True | Some bd => half_agrees bd (lc_mem l) addr n cap r al end) ->
  supported_check n al -> placed_at (output_lines os) pc lines ->
  (forall j, pc < j < pc + List.length lines -> cut j = false) ->
  (forall why, answer = Some (RTrap why) -> exists last, lreachable ge lo l last /\
    lc_mem last = lc_mem l /\ lfinal ge lo last (Semantics.Trap why) /\
    forall lower, guard_operand lo last lower cap) ->
  (forall j t, answer = Some ok -> placed_at (output_lines os) j tail ->
    j + List.length tail = pc + List.length lines -> bytes t = bytes u -> mapped t = mapped u ->
    get_reg S64 RAX t = addr -> get_reg S64 RCX t = lw ->
    (forall pm s st, body pm rc s st u -> body pm rc s st t) ->
    (reaches mode c pc u -> reaches mode c j t) ->
    (tail <> [] -> cut j = false) -> run (cut j) l j t) ->
  run false first pc u.
Proof.
  intros Built Unique X Frame Kind rc cut run addr lw lines answer Report H Root Link Move Slot Access Start Evidence N Here Inside Fail Pass.
  set (endpc := pc + List.length lines).
  set (stop := match answer with
    | Some (RVal _) => fun i => (i + List.length tail =? endpc)%nat || cut i
    | _ => cut end).
  refine (RootLoan.transfer a mode OutsideStep result ge lo c cut rep stop _ false first pc u _).
  { intros i. unfold stop. destruct answer as [[]|]; try auto. now rewrite orb_false_iff; intros [_ ?]. }
  refine (checked_until_by (result:=fun _ => result c) (fun _ => Failure c) os md x a (RootLoan.restricted a mode c) ge lo
    (RootLoan.next a mode OutsideStep result ge lo c cut rep) w (PacketTransfer.physical c) entry first l u K ro arrays p p base off delta amount cap side n r al pc tail stop
    Built Unique X Frame Kind Report H Root Link Move Slot Access Start Evidence N Here Inside _ _ Fail _).
  - intros i Lo Hi. change (i + List.length tail < endpc) in Hi. unfold stop. destruct answer as [[]|]; try (apply Inside; unfold endpc in Hi; lia).
    apply orb_false_iff. split; [apply Nat.eqb_neq|apply Inside]; unfold endpc in *; lia.
  - intros why Bad. fold addr answer in Bad. unfold stop. now rewrite Bad.
  - intros i t Ok Payload End Bytes Map AX CX Keep Path Open. fold addr answer in Ok. change (i + List.length tail = endpc) in End.
    assert (HereStop : stop i = true) by (unfold stop; rewrite Ok; cbn; now rewrite End,Nat.eqb_refl).
    rewrite HereStop. apply as_tree,SelectRun.leaf. refine (Pass i t Ok Payload End Bytes Map AX CX Keep _ Open).
    intro Reach. exact (Path (fun _ _ => Reach) eq_refl eq_refl).
Qed.
