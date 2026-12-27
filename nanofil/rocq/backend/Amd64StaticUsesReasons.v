(** A check name in the assembly report describes both
    an IR instruction and a fact about the emitted code.
    We recover the instruction and the corresponding machine
    theorem from each row, at its printed position.

    A [[half_check|half check]] establishes one comparison.
    The second comparison needs evidence about earlier
    visits. A row marked as reused has a live IR fact and
    likewise needs a history to justify the native address. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Maps Syntax Cfg Validate Evidence Walk Single Invariant.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Amd64Checks
  Amd64Guarded Amd64ReusePosition Amd64ReusedCheck Amd64Flow Amd64LoopGuard
  Amd64NativeSite Amd64NativeUses Amd64NativeReuseSetup Amd64NativeReuse
  Amd64LocalAccess Amd64LocalAccessGuard Amd64LocalAccessOperand Amd64LocalAccessKinds
  Amd64StaticUsesIndex Amd64StaticUsesMap Amd64StaticUsesMappedKind
  Amd64StaticUsesMappedHeap Amd64StaticUsesMappedLocal Amd64StaticUsesMappedReuse
  Amd64StaticUsesMapped Amd64StaticUsesLookup Amd64StaticUsesReport.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The name of a heap test

    Several IR checks emit the same full guard. The report
    gives the original operation, including the particular
    kind of [[renew|renewal]]. A half check names the bound
    that the machine tests at this site. *)

Inductive reported_test (q : name) (v : value) (n : Z) (r : rights) (al : Z)
    : option bound -> inst -> string -> Prop :=
| ReportCheck : reported_test q v n r al None
    (Let q A (Check 0 n r al) [v]) "check"
| ReportAhead own : reported_test q v n r al None
    (Let q A (CheckAhead 0 n r al own) [v]) "ahead"
| ReportRenew prior : reported_test q v n r al None
    (Let q A (Renew 0 n r al) [Tmp prior;v]) "renew"
| ReportHull low high : reported_test q v n r al None
    (Let q A (RenewHull 0 n r al) [Tmp low;Tmp high;v]) "renew_hull"
| ReportGuard guard : reported_test q v n r al None
    (Let q A (RenewIf 0 n r al) [v;Tmp guard]) "renew_if"
| ReportLimit limit : reported_test q v n r al None
    (Let q A (CheckLimit 0 n r al) [v;Tmp limit]) "check_limit"
| ReportLower earlier : reported_test q v n r al (Some Lower)
    (Let q A (HalfCheck Lower 0 n r al) [Tmp earlier;v]) "lower"
| ReportUpper earlier : reported_test q v n r al (Some Upper)
    (Let q A (HalfCheck Upper 0 n r al) [Tmp earlier;v]) "upper".

(** ## The evidence behind a row

    For a [[check]] in the heap or on a local object we
    split the assembly at the guard. For a reused access
    we identify the pointer named by the live fact and the
    setup that moves it to the operand register. *)

Inductive reported_reason md f code pc lines b k raw rest q x off need : string -> Prop :=
| ReportHeap j test v n r al side tag em setup ac :
    let i := Z.of_nat (plan_index (b_insts b) k) in
    let start := pc + List.length setup in
    let guard := guard_lines (reuse_context em) side n r al in
    let first := start + List.length guard in
    let body := reuse_body em (b_label b) i ac in
    k = S j -> skipn j (b_insts b) = test :: raw :: rest ->
    reported_test q v n r al side test tag ->
    off = 0%Z -> supported_check n al -> covers_operand x need n r al ->
    Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
    lines = setup ++ guard ++ body ->
    placed_at code start guard -> placed_at code first body ->
    heap_at_line code first em (b_label b) i ac x need ->
    (forall rt hs entry s,
       at_operands rt hs entry code s first em (b_label b) i ac side x need /\
       (previous_visits rt hs entry code s first side n ->
        at_operands rt hs entry code s first em (b_label b) i ac None x need)) ->
    reported_reason md f code pc lines b k raw rest q x off need tag
| ReportLocal j id start n r al rc obj ac :
    let i := Z.of_nat (plan_index (b_insts b) k) in
    let em := ReuseAllocated rc in
    let guard := local_guard (rc_cx rc) (b_label b) (decimal i) id start n r al in
    let first := pc + List.length guard in
    let body := local_body em (b_label b) i ac in
    k = S j ->
    skipn j (b_insts b) = Let q A (CheckLocal id start n r al) [] :: raw :: rest ->
    off = 0%Z -> local_parameters start n al -> covers_operand x need n r al ->
    nm_find id (cx_locals (rc_cx rc)) = Some obj ->
    Fuse.proven_access Fuse.Local raw q (AtLocal id start) = Some ac ->
    lines = guard ++ body -> placed_at code pc guard -> placed_at code first body ->
    (local_pass start (ls_size obj) n al = false ->
      forall rt hs s tail, run_flow rt hs (lines ++ tail) s = None) ->
    (forall rt hs entry s, local_entry code entry pc obj start n al = true ->
      local_entries rt hs entry code s first obj start n al) ->
    local_operands code pc first em ac obj start n al x need ->
    reported_reason md f code pc lines b k raw rest q x off need "local"
| ReportReused live fa em ac :
    let p := f_p fa in
    let once := s_once (fn_src md f) in
    let i := Z.of_nat (plan_index (b_insts b) k) in
    pending_check (b_insts b) k = None ->
    position_facts md f b k = Some (live,None) ->
    fact_of q live = Some fa ->
    (covered_access raw q (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) = true \/
     hull_covered raw q p (f_lo fa) (f_al fa) live once = true) ->
    Fuse.proven_access Fuse.Heap raw q (AtValue p) = Some ac ->
    access_place ac = AtValue p -> Fuse.access_offset ac = off ->
    lines = reuse_lines em (b_label b) i ac ->
    reuse_at_line code pc em (b_label b) i ac p x need raw q ->
    reported_reason md f code pc lines b k raw rest q x off need "reused".

Lemma located_reason md outputs item ordinal k f b raw rest q x off need pc lines :
  located_operand md outputs item ordinal k f b raw rest q x off need pc lines ->
  exists code,
    nth_error outputs item = Some [code] /\ placed_at code pc lines /\
    reported_reason md f code pc lines b k raw rest q x off need (guard_name b k).
Proof.
  intros (pl & code & Piece & Lowered & Located & Placed & Mapped).
  exists code. split; [exact Piece|]. split; [exact Placed|].
  destruct Mapped as
    [j test v side n r al Pending Index Before Shape Zero Supported Covers Heap
    |j id start n r al test Pending Index Before Zero Supported Covers Local
    |Pending Standalone Used].
  - destruct Heap as (pb & em & setup & ac & pos & _ & _ & _ & _ & _ & Selected &
      Position & _ & Guard & Access & Kind & Transfer).
    rewrite Located in Position. injection Position as <- ->.
    eapply ReportHeap with (j:=j) (test:=test) (v:=v) (side:=side) (n:=n) (r:=r)
      (al:=al) (em:=em) (setup:=setup) (ac:=ac); try assumption; try reflexivity.
    unfold guard_name. rewrite Pending. destruct Shape; try constructor.
    destruct side; constructor.
  - destruct Local as (_ & pb & rc & obj & ac & pos & _ & _ & _ & _ & _ & _ & _ &
      Slot & _ & Selected & Position & Guard & Access & Failed & Entries & Kind).
    rewrite Located in Position. injection Position as <- ->.
    unfold guard_name. rewrite Pending. unfold test.
    eapply ReportLocal with (j:=j) (id:=id) (start:=start) (n:=n) (r:=r)
      (al:=al) (rc:=rc) (obj:=obj) (ac:=ac); try assumption; try reflexivity.
    intros Bad rt hs s tail. rewrite <- app_assoc. exact (Failed Bad rt hs s tail).
  - destruct Used as (live & fa & em & ac & pos & Facts & Fact & Covers & Selected &
      Place & Delta & _ & _ & _ & Position & _ & Transfer).
    rewrite Located in Position. injection Position as <- ->.
    unfold guard_name. rewrite Pending.
    eapply ReportReused with (live:=live) (fa:=fa) (em:=em) (ac:=ac);
      try assumption; reflexivity.
Qed.

(** The row determines where the compiler put the instructions.
    Its check name determines which case of the operand proof
    applies there. *)
Theorem proof_map_explained md outputs item ordinal k tag pc text :
  mapped_positions md outputs ->
  In (item,ordinal,k,tag,pc,text) (proof_map md) ->
  exists f b raw rest q x off need code lines,
    raw_at md item ordinal k f b raw rest q x off need /\
    nth_error outputs item = Some [code] /\ placed_at code pc lines /\
    text = map rendered_line lines /\
    reported_reason md f code pc lines b k raw rest q x off need tag.
Proof.
  intros Sites Row.
  destruct (proof_map_sound _ _ _ _ _ _ _ _ Sites Row)
    as (f & b & raw & rest & q & x & off & need & lines & At & Located & -> & _ & Text).
  destruct (located_reason _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Located)
    as (code & Piece & Placed & Reason).
  exists f,b,raw,rest,q,x,off,need,code,lines.
  exact (conj At (conj Piece (conj Placed (conj Text Reason)))).
Qed.
