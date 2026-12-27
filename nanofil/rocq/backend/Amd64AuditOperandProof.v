(** We connect each heap row in the proof map with a
    successful audit of its guard. The assembly lookup
    recovers the same size, permission and alignment as
    the IR check. Every line in the sequence also maps
    back to this particular occurrence.

    A row identifies the site even in an unreachable
    block. Whenever execution does reach its payload,
    the guard theorem applies to that visit. Restoring
    the omitted comparison of a [[half_check|half check]]
    uses the earlier visits for that bound. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Compile
  Amd64Checks Amd64Access Amd64Guarded Amd64Compiled Amd64ReusedCheck
  Amd64ReusePosition Amd64LoopGuard Amd64LoopAttempt Amd64NativePolicy
  Amd64NativeSite Amd64NativeUses Amd64NativeReuseSetup Amd64NativeReuse
  Amd64StaticUsesIndex Amd64StaticUsesMap Amd64StaticUsesMappedLocal
  Amd64StaticUsesMapped Amd64StaticUsesLookup Amd64StaticUsesReport
  Amd64StaticUsesReasons Amd64StaticUsesReverse Amd64AuditGuard
  Amd64AuditFindGuard Amd64AuditOperand.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The evidence for a heap row

    The lookup supplies two positions. The first is the
    start of the address setup. The second follows the
    guard and begins the operand sequence. The reverse
    lookup counts from the first of these positions. *)

Definition recognized_heap md outputs item ordinal k tag pc text first found :=
  let sy := module_symbols md in
  exists f b raw rest q x need j test v side n r al pl code em ac setup,
    let i := Z.of_nat (plan_index (b_insts b) k) in
    let cx := reuse_context em in
    let start := pc + List.length setup in
    let guard := guard_lines cx side n r al in
    let body := reuse_body em (b_label b) i ac in
    let lines := setup ++ guard ++ body in
    raw_at md item ordinal k f b raw rest q x 0%Z need /\
    k = S j /\ skipn j (b_insts b) = test :: raw :: rest /\
    reported_test q v n r al side test tag /\
    supported_check n al /\ covers_operand x need n r al /\
    nth_error outputs item = Some [code] /\ lower_function sy f = Some pl /\
    selected_emitter sy f pl = Some em /\
    Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac /\
    first = start + List.length guard /\
    text = map rendered_line lines /\ placed_at code pc lines /\
    guard_match code first cx side n r al found /\
    (side = None -> nonzero_before code (start+2) = true) /\
    (forall d l, nth_error lines d = Some l ->
       lookup_source md item (pc+d) = Some (ordinal,k,tag,pc,d,rendered_line l)) /\
    (forall rt hs entry s,
       at_operands rt hs entry code s first em (b_label b) i ac side x need /\
       (previous_visits rt hs entry code s first side n ->
        at_operands rt hs entry code s first em (b_label b) i ac None x need)).

Local Lemma recognized_operands code start side n r al em b i ac raw q v x need found :
  let cx := reuse_context em in
  let guard := guard_lines cx side n r al in
  let first := start + List.length guard in
  supported_check n al -> covers_operand x need n r al ->
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  placed_at code start guard ->
  guard_match code first cx side n r al found ->
  placed_at code first (reuse_body em b i ac) ->
  forall rt hs entry s,
    at_operands rt hs entry code s first em b i ac side x need /\
    (previous_visits rt hs entry code s first side n ->
      at_operands rt hs entry code s first em b i ac None x need).
Proof.
  intros cx guard first Supported Covers Selected Raw Guard (Checked & _) Body rt hs entry s.
  split.
  - eapply tested_operands; [exact Selected|exact Raw|exact Body|].
    intros tick w Visit. eapply native_policy_covers; [exact Covers|].
    exact (guard_before_sound rt hs entry code s first cx (GuardTest side n r al) tick w
      Checked Visit).
  - intro Previous. eapply tested_operands; [exact Selected|exact Raw|exact Body|].
    exact (restored_entry _ _ _ _ _ _ _ _ _ _ _ _ _ Supported Covers Guard Previous).
Qed.

(** ## All report rows

    The predecessor selected in the IR determines which
    case applies. A [[check_ahead|check ahead]] becomes a
    full guard, while local objects and reused facts take
    separate paths through the emitter. *)

Theorem proof_map_guard md outputs item ordinal k tag pc text :
  mapped_positions md outputs ->
  In (item,ordinal,k,tag,pc,text) (proof_map md) ->
  (exists first found, guard_for_operand_in md outputs item ordinal k = Some (first,found) /\
     recognized_heap md outputs item ordinal k tag pc text first found) \/
  ((tag = "local" \/ tag = "reused") /\
    guard_for_operand_in md outputs item ordinal k = None).
Proof.
  intros Sites Row.
  destruct (proof_map_sound _ _ _ _ _ _ _ _ Sites Row) as
    (f & b & raw & rest & q & x & off & need & lines & At & Located & -> & _ & ->).
  assert (Reverse : forall d l, nth_error lines d = Some l ->
    lookup_source md item (pc+d) = Some (ordinal,k,guard_name b k,pc,d,rendered_line l)).
  { intros d l Step. eapply lookup_source_complete; [exact Sites|exact At|exact Located|exact Step]. }
  destruct Located as (pl & code & Piece & Lowered & Position & Placed & Mapped).
  pose proof (recognize_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ At Piece Lowered Position)
    as Locate.
  destruct At as (Fn & Block & Here & Raw).
  destruct (Sites item f Fn) as (pl' & code' & Piece' & Lowered' & _ & All).
  rewrite Piece in Piece'. injection Piece' as <-.
  rewrite Lowered in Lowered'. injection Lowered' as <-.
  destruct (All ordinal b k raw rest q x off need Block Here Raw) as
    ((pb & fi & pos & body & Plan & Label & At & Use & Position' & Selection & _) & _).
  rewrite Position in Position'. injection Position' as <- <-.
  unfold fused_use in Use.
  destruct Mapped as
    [j test v side n r al Pending Index Before Shape Zero Supported Covers Heap
    |j id start n r al test Pending Index Before Zero Supported Covers Local
    |Pending Standalone Used].
  - left. rewrite Pending in Use. destruct Use as (c & ac & -> & Pair).
    destruct (paired_heap _ _ _ _ _ _ _ _ _ _ Shape Pair) as (-> & _ & Selected & Place).
    destruct (emitter_layout _ _ _ _ _ _ _ _ _ _ _ _ Place Selection)
      as (em & setup & Emitter & Lines).
    rewrite Label in Lines. subst lines off.
    destruct (placed_split _ _ _ _ Placed) as (_ & Tail).
    destruct (placed_split _ _ _ _ Tail) as (Guard & Body).
    set (beginning := pc + List.length setup).
    set (first := beginning + List.length (guard_lines (reuse_context em) side n r al)).
    destruct (placed_guard_found _ _ _ _ _ _ _ Supported Guard) as (found & Match).
    exists first,found. split.
    + rewrite Locate, (recognize_selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Plan At Emitter eq_refl).
      now rewrite (proj1 (proj2 Match)).
    + exists f,b,raw,rest,q,x,need,j,test,v,side,n,r,al,pl,code,em,ac,setup.
      cbn zeta. split; [exact (conj Fn (conj Block (conj Here Raw)))|].
      split; [exact Index|]. split; [exact Before|]. split.
      * unfold guard_name. rewrite Pending. destruct Shape; try constructor.
        destruct side; constructor.
      * split; [exact Supported|]. split; [exact Covers|].
        split; [exact Piece|]. split; [exact Lowered|]. split; [exact Emitter|].
        split; [exact Selected|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact Placed|]. split; [exact Match|]. split.
        -- intros NoneSide. subst side. exact (full_guard_nonzero _ _ _ _ _ _ Guard).
        -- split; [exact Reverse|].
           exact (recognized_operands _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             Supported Covers Selected Raw Guard Match Body).
  - right. split; [left; unfold guard_name; now rewrite Pending|].
    destruct Local as (_ & pb' & rc & obj & ac & pos' & Plan' & _ & Inst & _).
    rewrite Locate. unfold recognize_plan. now rewrite Plan', Inst.
  - right. split; [right; unfold guard_name; now rewrite Pending|].
    rewrite Pending in Use. destruct Use as (live & fa & ac & _ & _ & -> & _).
    rewrite Locate. unfold recognize_plan. now rewrite Plan, At.
Qed.

Definition reports_side tag found :=
  match tag with
  | "check" | "ahead" | "renew" | "renew_hull" | "renew_if" | "check_limit" =>
      test_side found = None
  | "lower" => test_side found = Some Lower
  | "upper" => test_side found = Some Upper \/ test_side found = None
  | _ => False
  end.

Lemma recognized_side md outputs item ordinal k tag pc text first found :
  recognized_heap md outputs item ordinal k tag pc text first found ->
  reports_side tag found.
Proof.
  intros (f & b & raw & rest & q & x & need & j & test & v & side & n & r & al &
    pl & code & em & ac & setup & _ & _ & _ & Shape & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    (_ & _ & Choice) & _).
  destruct Shape; destruct Choice as [-> | [Upper ->]]; try discriminate; cbn [reports_side]; auto.
Qed.

(** The executable lookup returns a check of the reported
    kind or a stronger full check in place of its upper
    suffix. Only the local and reuse cases return no guard. *)
Theorem compiled_guard_for_operand md outputs item ordinal k tag pc text :
  Validate.valid md = Some true ->
  force_pieces (module_code_allocated md) = Some outputs ->
  In (item,ordinal,k,tag,pc,text) (proof_map md) ->
  match guard_for_operand md item ordinal k with
  | Some (first,found) =>
      reports_side tag found /\ recognized_heap md outputs item ordinal k tag pc text first found
  | None => tag = "local" \/ tag = "reused"
  end.
Proof.
  intros Valid Forced Row.
  destruct (proof_map_guard _ _ _ _ _ _ _ _ (validated_mapped_positions _ _ Valid Forced) Row)
    as [(first & found & Seen & Recognized)|(Other & Seen)];
    unfold guard_for_operand; rewrite Forced, Seen.
  - split; [eapply recognized_side; exact Recognized|exact Recognized].
  - exact Other.
Qed.
