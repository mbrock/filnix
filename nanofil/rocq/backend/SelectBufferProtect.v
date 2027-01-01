(** The callee writes the result and then restores the thread's top
    word. Both writes stay in the outer call's reserved space. The
    runtime keeps the headers of returned pointers outside that space,
    including the singleton that can replace a freed object. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Validate.
From Backend Require Import Plan Abi Layout Regs Amd64Word Amd64Machine Amd64Frame
  Amd64Checks Amd64NativeHeap Amd64StaticUsesLines Located LocatedAllocation LocatedTyped
  SelectDriver SelectRep SelectTerms SelectCopy SelectFamilies SelectFootprint
  SelectBuffer SelectBufferLoad SelectBufferTyped SelectBufferPop SelectBufferRet.
From Backend Require SelectBufferInputs SelectRuntime SelectRetained ResultRow ResultExit.
Import ListNotations.
Local Open Scope Z_scope.
Module R := SelectRuntime.

(** A retained object uses its own header, even if it has been freed.
    A redirected pointer uses the runtime's singleton. An empty lower
    needs only the fact that the bytes being written are nonnegative. *)
Lemma outside w md outer l u K ro arrays lw cap :
  R.ready w md outer -> SelectRetained.retained_on w md outer l u K ro arrays ->
  R.home_lower w K (lc_mem l) ro u lw cap ->
  forall y, lw-16 <= y < lw -> 0 <= y -> ~ reserved (call_machine outer) y.
Proof.
  intros Ready Held Root y Y Positive Reserved.
  assert (NotMeta : ~ R.metadata w y) by
    (intro Meta; exact (proj2 (proj2 (proj2 (R.initial_origins _ _ _ Ready)) y Meta) Reserved)).
  destruct Root as [[[Native Keep]|(i & obj & _ & _ & _ & _ & _ & -> & _)]|
    [(f & _ & Fn & _)|[(b & _ & -> & Opaque & _)|(k & i & _ & -> & Handle)]]].
  - destruct Native as [|i obj Found]; [lia|].
    assert (Tracked : K i).
    { destruct Keep as [E|(d & E & H)]; unfold object_cap in E;
        destruct (ro i); try discriminate; destruct (ro d); congruence. }
    pose proof (SelectRetained.protected_at _ _ _ _ _ _ _ _ Held y
      (R.protect_reserved _ _ _ _ _ _ _ Reserved) i obj Tracked Found) as [[A|A] _]; lia.
  - apply NotMeta. now left.
  - apply NotMeta. right; right; left. exists f,lw. split; [exact Fn|now left].
  - apply NotMeta. right; right; right. exists b. auto.
  - destruct (SelectRetained.shadows_at _ _ _ _ _ _ _ _ Held) as (_ & _ & _ & _ & Away).
    apply (Away y); [exists k,i; auto|now constructor].
Qed.

Section Return.
Variables (w : R.world) (md : Syntax.module) (x : plan_item) (outer c : function_call)
  (rt : Amd64Flow.linkage) (ge : genv) (K : tracked) (ro : oid -> bool) (arrays : oid -> Z)
  (m : Memory.mem) (st : store) (locals : list (name * option oid)) (cs : list (lframe * pending))
  (b : name) (v z : value) (fuel n : Z) (u : machine).
Let s := SelectBuffer.entry c.
Let o := call_machine outer.
Let rc := context x.
Let e := view (lo_place (layout_of md) (fn x)) st.
Let j := JRets [v;z].
Let l := at_inst (fn x) st locals cs b [] j m fuel.
Hypothesis Ready : R.ready w md outer.
Hypothesis Held : SelectRetained.retained_on w md outer l u K ro arrays.
Hypothesis Thread : tls s = tls o.
Hypothesis Floor : limit o - stack_slack <= stack s + 8.
Hypothesis Within : forall y, area c n y -> stack s + 8 <= y < stack o + 8.

Lemma safe lw cap : R.home_lower w K m ro u lw cap ->
  (forall y, lw-16 <= y < lw -> ~ area c n y) /\ header rc c lw.
Proof.
  intro Root. pose proof (outside w md outer l u K ro arrays lw cap Ready Held Root) as Away.
  split.
  - intros y Y A. specialize (Within y A). pose proof (get_reg_range S64 RSP s) as Nonneg.
    fold (stack s) in Nonneg. apply (Away y Y); [lia|left; unfold o in *; lia].
  - intros _ y Y. unfold off_top. fold s. rewrite Thread.
    pose proof (get_reg_range S64 RDI o) as Nonneg. fold (tls o) in Nonneg.
    destruct (Z_lt_ge_dec y (tls o+16)); [now left|]. right.
    destruct (Z_lt_ge_dec y (tls o+24)); [|lia]. exfalso. apply (Away y Y); [lia|right; left; fold o; lia].
Qed.

Hypothesis Low : lower_function (module_symbols md) (fn x) = Some (lowered x).
Hypothesis C : allocated_context (module_symbols md) (fn x) (lowered x) = Some rc.
Hypothesis Homes : SelectRep.homes (placement_of x) rc s st u.
Hypothesis Reads : located_operands (layout_of md) l.
Hypothesis Bp : regs u RBP = stack s - 8.
Hypothesis Current : SelectRetained.demands w md K m ro u (lc_frame l) (stack s - 8) [].

(** The destination encoding forgets which singleton the collector
    chose. Recover that information from the retained slot at the jump. *)
Lemma slot_header src lw : In src [v;z] -> pointer_source x src = true ->
  lower rc u src lw -> header rc c lw.
Proof.
  intros Here Ok Read. destruct src as [t|a|]; [| |contradiction].
  - apply andb_true_iff in Ok as [Word Slot]. destruct (lower_at _ _ Slot) as (d & S & Place).
    destruct Read as (d' & S' & <-). unfold rc in S'. assert (d' = d) as -> by congruence.
    assert (Use : In t (next_uses (lf_at (lc_frame l)))) by
      (destruct Here as [->|[->|[]]]; [now left|destruct v; cbn; auto]).
    assert (Pm : lo_place (layout_of md) (fn x) = placement_of x).
    { change (function_placement (module_symbols md) (fn x) = placement_of x).
      unfold function_placement. now rewrite Low,C. }
    pose proof (word_member _ _ _ Word) as Member.
    pose proof (Reads t P Use) as Get. cbn [l at_inst lc_frame lf_fn lf_store] in Get. rewrite Pm in Get.
    specialize (Get Member). destruct Get as (val & _ & Get & _). pose proof Get as Exact.
    unfold read_temp in Get. destruct (st (pm_home _ _)) as [[i| |]| |]; try discriminate Get.
    destruct (st (pm_lower _ _)) as [| |cap]; try discriminate Get. injection Get as <-.
    pose proof (Current t (mkPtr i cap) Member (LocatedNeed.operand _ _ _ Use) ltac:(simpl; tauto)) as Root.
    cbn [l at_inst lc_frame lf_fn lf_store] in Root. rewrite Pm in Root.
    unfold slot_address. rewrite Bp. exact (proj2 (safe _ _ (Root Exact d Place))).
  - change (lw = 0) in Read. subst lw.
    assert (Zero : R.home_lower w K m ro u 0 CNone) by (left; left; split; [constructor|now left]).
    exact (proj2 (safe _ _ Zero)).
Qed.

(** The source reads that supply the result also protect the headers
    through the final store to the thread record. *)
Theorem protected_return pb ws : valid md = Some true -> In (IFunc (fn x)) md -> call_function c = fn x ->
  In pb (pl_blocks (lowered x)) -> pb_jump pb = PReturnBuffer ws ->
  pl_return (lowered x) = Buffer n -> lower_jump (fn_ret (fn x)) (Buffer n) j = PReturnBuffer ws ->
  exists ks vals, fn_ret (fn x) = RTuple ks /\ map2_option (value_x ge e) ks [v;z] = Some vals /\
    SelectBufferRet.protected (R.function_lower w) K ro m c n u rt rc ws (Rets vals).
Proof.
  intros V M Fn B J Proto Jump.
  destruct (SelectBufferInputs.supplied w md x c rt ge K ro m st locals cs b v z fuel n u
    Low C Homes Reads Bp Current (fun src p lw _ _ _ Root => proj1 (safe _ _ Root))
    pb ws V M Fn B J Proto Jump) as (ks & vals & Ret & Eval & sig & words & Sig & E & Sources).
  exists ks,vals. split; [exact Ret|]. split; [exact Eval|].
  exists sig,words. split; [exact Sig|]. split; [exact E|]. split; [exact Sources|].
  destruct (SelectBufferInputs.row md _ x pb ws V M Low C B J)
    as (k & h & size & a & d & R & Large & Size & Code & A & D).
  rewrite Fn,R in Sig. injection Sig as <-. rewrite Proto in Size. injection Size as <-.
  rewrite R in Jump. unfold j in Jump. rewrite (proj1 (ResultRow.row_made _ _ v z Large)),Code in Jump.
  assert (Same : v = a /\ z = d).
  { destruct Large as [H|[H|[H|[]]]]; injection H as <- <- _; now injection Jump. }
  destruct Same as [<- <-]. rewrite Code in Sources.
  assert (First : In v [v;z]) by now left.
  assert (Second : In z [v;z]) by (right; now left).
  inversion E; subst; cbn [headers];
    repeat match goal with H : Forall2 _ _ (_::_) |- _ => inversion H; clear H; subst end;
    try split; first [apply (slot_header _ _ First A); assumption | apply (slot_header _ _ Second D); assumption].
Qed.
End Return.
