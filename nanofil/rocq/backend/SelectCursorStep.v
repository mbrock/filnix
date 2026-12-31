(** A variadic function gets its argument pointer from a hidden
    binding. The allocator keeps that pointer live until the last
    instruction that takes the address of a variadic argument. *)

From Stdlib Require Import List String ZArith Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Regs Located LocatedAllocation LocatedNeed Gimso SelectRep
  SelectDriver SelectCompare SelectLiveness SelectRuntimePoll SelectFile Amd64Word Amd64Machine Amd64Flow.
From Backend Require SelectTyped SelectRuntime SelectFootprint.
Import ListNotations.
Local Open Scope Z_scope.

(** The type of the hidden [[snapshot]] depends on the initial bindings,
    regardless of how the caller delivered the arguments. *)
Lemma snapshot_value md ge c l label d off rest j :
  let fr := lc_frame l in let f := lf_fn fr in let pm := lo_place (layout_of md) f in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectTyped.inputs_ok md c -> reached md ge c l ->
  lf_at fr = Exec label (Let d P VaArgs [Const off] :: rest) j ->
  In (va_snapshot,P) (function_temps f) -> exists p,
    lookup va_snapshot (view pm (lf_store fr)) = Some (WPtr p) /\
    read_temp pm (lf_store fr) va_snapshot P = Some (WPtr p).
Proof.
  intros fr f pm V Plain Reads Env Ready Reach At Temp.
  destruct (reached_live_member _ _ _ _ V Plain Reads Env (proj1 Ready) Reach) as (state & Link & _ & History).
  destruct (SelectTyped.needed_pointer_inputs _ _ _ _ _ _ V Plain Env Ready Link History Temp
    ltac:(change (needed f (lf_at fr) va_snapshot); rewrite At; apply LocatedNeed.snapshot)) as [p Read].
  exists p. split; [|exact Read].
  assert (Member : In (IFunc f) md) by (unfold f,fr; inversion Link; subst; assumption).
  rewrite (pointer_view md f _ _ V Member Temp).
  exact Read.
Qed.

Section Consume.
Context (md : Syntax.module) (ge : genv) (f : func) (st : store) (locals : list (name * option oid))
  (cs : list (lframe * pending)) (b d q : name) (k : class) (rest : list inst) (j : jump) (m : mem) (fuel : Z) (p : ptr).
Let lo := layout_of md.
Let pm := lo_place lo f.
Let e := view pm st.
Let op := Let d k VaArg [Tmp q].
Let l := cursor f st locals cs b (op :: rest) j m fuel.
Hypothesis ListValue : lookup q e = Some (WPtr p).

Lemma consume r next : va_arg_res k p m = Some (r,next) ->
  inst_step ge (frame_of lo (lc_frame l)) m op = Some (bind_res d r e locals next).
Proof.
  intro Result. change (inst_step ge (Semantics.mkFrame f e locals None (Exec b (op :: rest) j)) m op =
    Some (bind_res d r e locals next)).
  cbn [op inst_step fr_env op_arg_classes map2_option value_x]. rewrite ListValue.
  cbn [word_at_class map2_option op_res]. rewrite Result. destruct k; reflexivity.
Qed.

(** The argument has already been read when the runtime overwrites
    the scratch registers. The destination receives the new word after
    those registers have lost their old contents. *)
Lemma advanced t last x next : va_arg_res k p m = Some (RVal x,next) ->
  writes pm [d] e (put d x e) (after_poll st t) last ->
  lstep ge lo l (cursor f last locals cs b rest j next fuel).
Proof.
  intros Get Write. eapply lstep_local with (s0:=st) (s1:=after_poll st t) (s2:=last)
    (c':=mkConfig (Semantics.mkFrame f (put d x e) locals None (Exec b rest j)) (callers_of lo cs) next fuel);
    [apply loses_same| |reflexivity| |exact Write|apply loses_same].
  - apply step_next. change (step ge (config_of lo l) = Next (mkConfig
      (Semantics.mkFrame f (put d x e) locals None (Exec b rest j)) (callers_of lo cs) next fuel)).
    cbn [step config_of c_frame c_mem frame_of fr_at lf_at lc_frame lc_mem cursor l].
    pose proof (consume _ _ Get) as Step. unfold l,cursor in Step. cbn [lc_frame] in Step. rewrite Step. destruct k; reflexivity.
  - intros h Keep. apply (poll_loses (Abi.module_symbols md) f st t). intro Scratch. apply Keep.
    split; [destruct k; discriminate|exact Scratch].
Qed.

Lemma refused reason : va_arg_res k p m = Some (RTrap reason,m) -> lfinal ge lo l (Trap reason).
Proof.
  intro Get. exists st. split; [apply loses_same|]. change (final ge (config_of lo l) (Trap reason)).
  unfold final. cbn [step config_of c_frame c_mem frame_of fr_at lf_at lc_frame lc_mem cursor l].
  pose proof (consume _ _ Get) as Step. unfold l,cursor in Step. cbn [lc_frame] in Step. rewrite Step. destruct k; reflexivity.
Qed.

(** The runtime can stop on the list word or on the cell it points
    to. Both checks belong to this one IR instruction. *)
Lemma reported w K ro arrays v why :
  SelectRuntime.cursor_input w K m ro arrays v p k -> SelectRuntime.cursor_failure w v why ->
  exists reason, lfinal ge lo l (Trap reason) /\
    helper_trap "filc_get_next_ptr_bytes_for_va_arg"%string m v why reason.
Proof.
  intros Input (lw & diag & -> & Failure).
  destruct (Failure _ _ _ _ _ _ Input) as (reason & Get & Diagnosis).
  exists reason. split; [exact (refused _ Get)|].
  destruct Diagnosis as [(cap & _ & Match)|Special].
  - left. now exists ro,cap.
  - right. left. split; [reflexivity|]. exists K,ro,arrays,(ptr_cap p).
    destruct Input as (_ & _ & Heap & _ & Lower & _). exact (conj Heap (conj Lower Special)).
Qed.
End Consume.

(** Taking the address does not read the packet. Even a null snapshot
    supplies a [[capability]] to copy unchanged beside the new address. *)
Lemma address md ge f st last locals cs b rest j m fuel d off p :
  let lo := layout_of md in let pm := lo_place lo f in let e := view pm st in
  let x := WPtr (mkPtr ((ptr_addr p + off) mod 2^64) (ptr_cap p)) in
  lookup va_snapshot e = Some (WPtr p) -> writes pm [d] e (put d x e) st last ->
  lstep ge lo (cursor f st locals cs b (Let d P VaArgs [Const off] :: rest) j m fuel)
    (cursor f last locals cs b rest j m fuel).
Proof.
  intros lo pm e x Word Write. eapply lstep_local with (s0:=st) (s1:=st) (s2:=last)
    (c':=mkConfig (Semantics.mkFrame f (put d x e) locals None (Exec b rest j)) (callers_of lo cs) m fuel);
    [apply loses_same| |reflexivity|apply loses_same|exact Write|apply loses_same].
  apply step_next. cbn [step config_of with_store c_frame c_mem frame_of fr_at lf_at lc_frame lc_mem cursor
    fr_doomed lf_doomed inst_step fr_env lf_store lf_fn]. fold pm e. rewrite Word. reflexivity.
Qed.
