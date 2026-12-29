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
  SelectAccessSetup SelectMoves SelectLet SelectHalf.
From Backend Require Amd64NativeReuseSetup SelectPanic SelectReturn SelectStack SelectInv LocatedNeed.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition checked_lines rc p delta side n r al tail :=
  address_lines rc p delta ++ rlower_load rc (Tmp p) "rcx"%string ++
  guard_lines (rc_cx rc) side n r al ++ tail.

(** The failure path writes the link after the check has used its
    scratch registers. The frame and the pointer's [[lower]] must
    still describe the same call at that point. *)
Definition report_ready w md c rc entry u K m ro off cap :=
  SelectRuntime.ready w md c /\ tls entry = tls (call_machine c) /\ SelectReturn.exit_area rc entry u /\
  (exists pm st, body pm rc entry st u) /\
  SelectRuntime.home_lower w K m ro u (SelectRuntime.word_at u (get_reg S64 RBP u-off)) cap.

Lemma report_at w md os {rt} (a : addresses rt (output_lines os)) c entry first u K m ro fr p ptr off pl rc pm st :
  SelectRuntime.ready w md c -> SelectInv.active_frame w md os a c entry first u ->
  Abi.lower_function (Abi.module_symbols md) (lf_fn (lc_frame first)) = Some pl ->
  allocated_context (Abi.module_symbols md) (lf_fn (lc_frame first)) pl = Some rc -> body pm rc entry st u ->
  demands w md K m ro u fr (get_reg S64 RBP u) [] -> In (p,P) (function_temps (lf_fn fr)) ->
  In p (next_uses (lf_at fr)) ->
  let placement := lo_place (layout_of md) (lf_fn fr) in
  read_temp placement (lf_store fr) p P = Some (WPtr ptr) -> pm_lower placement p = HSlot off ->
  report_ready w md c rc entry u K m ro off (ptr_cap ptr).
Proof.
  intros Ready Active Plan Ctx Body Roots Member Use placement Bits Slot.
  destruct (SelectInv.suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & _).
  destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS).
  split; [exact Ready|]. split; [exact TLS|]. split; [exact (SelectInv.area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)|].
  split; [now exists pm,st|]. exact (Roots p ptr Member (LocatedNeed.operand _ _ _ Use) ltac:(simpl; tauto) Bits off Slot).
Qed.

Theorem checked_segment {functions : FileCall.table} os md x {rt} (a : addresses rt (output_lines os)) hs ge lo rep
    w c entry first l u K ro arrays p src off delta amount cap side n r al pc tail :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectPanic.link_ok (context x) = true ->
  In (mkKind n (rights_write r) al) (access_check_kinds (pl_blocks (lowered x))) ->
  let rc := context x in let cut := cuts os md in
  let run := segment FileCall.owned (FileCall.result functions) a hs ge lo cut rep c in
  let addr := raw_address (get_reg S64 (home_register src) u) amount in
  let lw := read_at S64 (bytes u) (get_reg S64 RBP u - off) in
  let lines := checked_lines rc p delta side n r al tail in
  let answer := access_res (lc_mem l) addr cap n r al in
  report_ready w md c rc entry u K (lc_mem l) ro off cap ->
  retained_on w md c l u K ro arrays -> lower_on K (lc_mem l) ro u lw cap -> linked_lower rt ro lw cap ->
  nm_find p (rc_reg rc) = Some src -> offset_at rc u delta amount ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some off -> slot_access rc c entry (lc_mem first) u off S64 Read ->
  lreachable ge lo first l ->
  (match side with None => True | Some bd => half_agrees bd (lc_mem l) addr n cap r al end) ->
  supported_check n al -> tail <> [] -> placed_at (output_lines os) pc lines ->
  (forall j, pc < j < pc + List.length lines -> cut j = false) ->
  (forall why, answer = Some (RTrap why) -> exists last, lreachable ge lo l last /\
    lc_mem last = lc_mem l /\ lfinal ge lo last (Semantics.Trap why)) ->
  (forall j t, answer = Some ok -> placed_at (output_lines os) j tail ->
    j + List.length tail = pc + List.length lines -> bytes t = bytes u -> mapped t = mapped u ->
    get_reg S64 RAX t = addr -> get_reg S64 RCX t = lw ->
    (forall pm s st, body pm rc s st u -> body pm rc s st t) ->
    (amd64_reaches a c pc u -> amd64_reaches a c j t) -> run false l j t) ->
  run false first pc u.
Proof.
  intros Built Unique X Frame Kind rc cut run addr lw lines answer Report H Root Link Reg Imm Slot Access Start Evidence N Nonempty Here Inside Fail Pass.
  set (guard := guard_lines (rc_cx rc) side n r al).
  refine (setup_segment a c lo first entry rc p src delta amount off u hs ge cut rep pc (guard ++ tail) l
    Reg Imm Slot Access Start Here _ Inside _); [destruct side as [[]|]; discriminate|].
  intros Len Placed A B Setup. destruct (Amd64NativeReuseSetup.placed_split _ _ _ _ Placed) as [Guard Payload].
  set (v := set_reg S64 RCX lw (set_reg S64 RAX addr u)).
  change (get_reg S64 RAX v = addr) in A. change (get_reg S64 RCX v = lw) in B.
  change (List.length lines = S (S (List.length (guard ++ tail)))) in Len. rewrite length_app in Len.
  rewrite <- B in Root,Link. unfold answer in Pass,Fail. rewrite <- A in Pass,Fail,Evidence.
  refine (guard_segment a c lo l hs ge cut rep w md u K ro arrays v cap (rc_cx rc) side n r al _
    H eq_refl eq_refl Root Link N Evidence Guard _ _ _).
  - intros j Bounds. apply Inside. fold guard in Bounds. lia.
  - intros t Keep Ok Checked. fold guard. rewrite Inside by (assert (0 < List.length tail) by (destruct tail; [contradiction|cbn; lia]); lia).
    pose proof Keep as (Bytes & Map & Regs).
    apply Pass; [exact Ok|exact Payload|lia|exact Bytes|exact Map| | | |].
    + unfold get_reg in *. now rewrite Regs by discriminate.
    + unfold get_reg in *. now rewrite Regs by discriminate.
    + intros pm s st Body. apply (checked_body _ _ _ _ _ _ Keep).
      apply scratch_body; [apply scratch_body; auto|auto].
    + intro Reach. exact (Checked (Setup Reach)).
  - intros t why Keep Bad. destruct (Fail why Bad) as (last & Path & Mem & Final).
    destruct Report as (Ready & TLS & Area & (pm & st & Body) & Home).
    assert (State : body pm rc entry st t).
    { apply (checked_body _ _ _ _ _ _ Keep). apply scratch_body; [apply scratch_body; auto|auto]. }
    destruct Keep as (Bytes & Map & Regs).
    assert (Same : forall r, r <> RDX -> get_reg S64 r t = get_reg S64 r v).
    { intros z Ne. unfold get_reg. now rewrite Regs. }
    refine (failure_segment os md x a hs ge lo rep w c l last u t K ro arrays cap n r al why entry
      Built Unique X Frame Kind Ready (proj1 (proj1 Access)) TLS (body_frame _ _ _ _ _ State) _ H Map Bytes _ N _ Path Mem Final).
    + destruct Area as [? ? ? ? ? ? Mapped ? ?]. constructor; try assumption.
      intros y Y. unfold accessible. rewrite Map. now apply Mapped.
    + rewrite Same by discriminate. rewrite B. exact Home.
    + rewrite Same by discriminate. exact Bad.
Qed.
