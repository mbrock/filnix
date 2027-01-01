(** A buffered child returns to the middle of its caller's call item.
    We follow its saved return address through the stores and the
    caller's copies. The child needs the usual [[frame]] facts, but
    its continuation must remember the loan of the result area. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Abi Layout EmitObject Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64Compiled Amd64Survives
  Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectFragment SelectTerms SelectStack
  SelectCall SelectInv SelectRouting SelectLayout SelectDriver SelectWindows SelectCopy
  ResultArea ResultExit SelectBuffer Amd64StaticUsesLines SelectReturn.
From Backend Require SelectSavedSuspend SelectSavedReturn SelectSavedSend SelectSavedContinue SelectSavedMap
  SelectRuntime SelectRetained SelectLocalState LocatedReplay SelectEndLocals SelectBank SelectTyped
  SelectResult SelectImportLane SelectSuspended SelectBufferCall ResultRow SelectSavedEpilogue
  SelectSavedCall SelectBufferWrapped SelectBufferStep SelectBufferPreserve SetjmpResult.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The ordinary direct tuple channel carries two longs. A pending
    tuple containing a pointer therefore singles out the saved buffer
    among the continuations that the caller can install. *)
Lemma recover {rt os} (a : addresses rt (output_lines os)) w md outer s g lf rs cs :
  In P (map snd rs) ->
  returns_to w md os a outer s g ((lf,mkPending (CTuple rs) None)::cs) ->
  buffered_case w md os a outer s g lf (mkPending (CTuple rs) None) cs
    (fun parent => returns_to w md os a outer parent (lf_fn lf) cs).
Proof.
  intros Pointer [Direct|[[_ Adapter]|[Thunk|[Promoted|Buffered]]]]; [| | | |exact Buffered].
  - destruct Direct as (inner & rc & d & pc & _ & _ & _ & Eq & _).
    destruct d as [[[x|]|x]|p x|x y]; try discriminate. injection Eq as ->. simpl in Pointer. intuition discriminate.
  - destruct Adapter as (inner & rc & d & pc & par & before & ls & _ & _ & _ & Eq & _ & Home & _).
    destruct d as [[[x|]|x]|p x|x y]; try discriminate. exfalso. exact Home.
  - destruct Thunk as (inner & rc & d & pc & par & before & ls & e & mid & out & alloc & pop & _ & _ & _ & Eq & _).
    destruct d as [[x|]|x]; discriminate.
  - destruct Promoted as (inner & rc & d & pc & par & before & ls & _ & _ & _ & _ & Eq & _ & Home & _).
    destruct d as [[[x|]|x]|p x|x y]; try discriminate. exfalso. exact Home.
Qed.

Lemma entered v addr : (8 <= stack v)%Z -> enters v (push_address v addr).
Proof.
  intro Room. constructor.
  - now apply pushed_stack.
  - intros q Q. unfold push_address. cbv zeta. now rewrite get_set_reg_other.
  - reflexivity.
  - intros x X. unfold push_address. cbn [set_reg set_bytes bytes]. apply write_bytes_outside.
    pose proof (get_reg_range S64 RSP v). unfold stack in *. rewrite wrap_small by lia.
    change (x < get_reg S64 RSP v - 8 \/ get_reg S64 RSP v - 8 + 8 <= x)%Z. lia.
Qed.

(** The caller chain pushes the return address after the argument
    moves. The processor pushes it first. The two orders agree on
    the bytes and registers that describe the child at exit. *)
Lemma shift v addr rc pm st u :
  let t := push_address (taken v) addr in let s := taken (push_address v addr) in
  body pm rc t st u -> exit_area rc t u -> body pm rc s st u /\ exit_area rc s u.
Proof.
  intros t s [Homes [BP [SP [Thread [Regs Words]]]]] Area.
  destruct (SelectSavedMap.anchor v addr) as (Stack & TLS & Limit & Head). fold t s in Stack,TLS,Limit,Head.
  assert (Bytes : bytes t = bytes s) by reflexivity.
  assert (Same : forall r, get_reg S64 r t = get_reg S64 r s) by (intros []; reflexivity).
  split.
  - constructor.
    + intros x k h X Occ. specialize (Homes x k h X Occ). destruct h; unfold contents,at_slot in *; now rewrite ?Stack in Homes.
    + split; [now rewrite <- Stack|]. split; [unfold at_slot in *; now rewrite <- Stack|].
      split; [exact Thread|]. split; [intros; rewrite <- Same; now apply Regs|].
      intros p d Saved. apply Words. unfold SelectRep.saved,at_slot in Saved |- *. rewrite Stack,TLS,Bytes.
      rewrite (Same RBP),(Same RAX). destruct Saved as [A|[A|[A|[(r & off & A)|A]]]].
      * now left.
      * right; now left.
      * right; right; now left.
      * right; right; right; left. exists r,off. now rewrite Same.
      * right; right; right; now right.
  - destruct Area. constructor; unfold at_slot in *; rewrite ?Stack,?TLS,?Limit in *; assumption.
Qed.

(** The saved call describes the child at entry. Its caller chain
    proves that the parent's bytes are still there at the return.
    The same retained objects justify both the return stores and
    the caller's collector map after the copies. *)
Theorem dispatch {rt os} (a : addresses rt (output_lines os)) (mode : routing a)
    (result : FileCall.exit_contract) (outside : OpenIR.effect) w md ge allow
    outer parent c l before n u m rs args idx payload reads tag ch fuel
    x block eb b pre group post off locals v p r blk sent st child_locals label left right hs next :
  let f := fn x in let g := call_function c in let res := CTuple rs in let sy := module_symbols md in
  let rc := context x in let ws := fast_args args in
  let op := EPlain idx (PAbi (SelectSavedSuspend.actions g tag n args ch)) in
  let rest := flat_map source post ++ residual b (pre ++ group :: post) in
  let lf := mkLFrame f (lf_store (lc_frame l)) locals None (Exec (b_label b) rest (b_jump b)) in
  let site := start os x + length (SelectSavedSend.setup rc n ws) in
  let addr := address_of a (S site) in let anchor := push_address (taken v) addr in
  let pd := mkPending res None in let j := JRets [left;right] in
  let ret := at_inst g st child_locals ((lf,pd)::lc_callers l) label [] j m fuel in
  let saved := SelectSavedReturn.continuation w md os rt a outer parent c l before lf (lowered x) rc n ws site (entry c) in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) -> In (IFunc g) md ->
  action x = Instruction block eb off op -> nth_error (fn_blocks f) block = Some b ->
  nth_error (allocated_blocks (lowered x)) block = Some eb -> aligned (lowered x) b eb (pre ++ group :: post) ->
  flat_map chosen pre = firstn off (eb_insts eb) -> chosen group = [op] -> real_head rest ->
  In (Call res (Global (fn_name g)) args) (source group) ->
  lower_inst sy payload reads (FPlain (Call res (Global (fn_name g)) args)) =
    Some (PAbi (SelectSavedSuspend.actions g tag n args ch)) ->
  call_machine c = push_address v addr -> SelectLocalState.live w md outer l before ->
  (local_objects f <> [] -> SelectLocalState.remaining (lf_at lf) <> [] -> SelectRuntime.nested md) ->
  lower_function sy g = Some p -> allocated_context sy g p = Some r -> pl_return p = Buffer n ->
  In blk (pl_blocks p) -> pb_jump blk = PReturnBuffer sent -> lower_jump (fn_ret g) (Buffer n) j = PReturnBuffer sent ->
  SelectRuntime.origin_links w rt -> program_ok md ge -> SelectRuntime.ready w md outer ->
  returns_outside a outer /\ services mode w md outer ->
  (exists pc, label_pc (output_lines os) (call_label outer) = Some pc) ->
  reached md ge outer ret -> LocatedReplay.replay md ge outer ret -> backed outer u ->
  frame_ready ret -> @frame_at w md rt saved outer anchor ret u -> SelectRetained.resident w md outer ret u ->
  SelectLocalState.live w md outer ret u -> balance w allow outer (lc_frame ret) (lc_callers ret) m ->
  exists m' t events target, invalidate_locals child_locals m = Some m' /\
    run_from rt hs (rpjump_lines r label next (PReturnBuffer sent)) 0%Z None u = Some (Returned target,t,events) /\
    line_at a target = Some (S site) /\
    (forall current, SelectSavedEpilogue.path a outer (layout_of md) current
      (rpjump_lines r label next (PReturnBuffer sent)) u) /\
    run_by mode (OutsideStep:=outside) FileCall.owned result ge (layout_of md) (cuts os md)
      (region_post m' (rep os md (inv_by w md os a ge allow mode))) outer false ret (S site) t.
Proof.
  intros f g res sy rc ws op rest lf site addr anchor pd j ret saved Built X G Act B E Aligned Prefix Pick Head Call Lower
    Push Parent Nest Plan Alloc Buf Block Row Jump Origins Program Ready External Origin Path Replay Back (_ & Empty & Neg & _)
    [(q & rc' & Low & Chosen & Body) _ Area _ (ls & Chain & Count) Links Cont _ Limit _]
    (K & ro & arrays & Heap & [Excluded _] & [Live _] & Older & Slots & Lock) Local Bank.
  pose proof (Area p r Plan Alloc) as Room.
  change (lower_function sy g = Some q) in Low. rewrite Plan in Low. injection Low as <-.
  change (allocated_context sy g p = Some rc') in Chosen. rewrite Alloc in Chosen. injection Chosen as <-.
  change (body (function_placement sy g) r anchor st u) in Body. unfold function_placement in Body.
  rewrite Plan,Alloc in Body.
  assert (Shift : entry c = taken (push_address v addr)) by (unfold entry; now rewrite Push).
  destruct (shift v addr r _ _ _ Body Room) as [State Exit]. rewrite <- Shift in State,Exit.
  destruct (SelectSavedMap.anchor v addr) as (Stack & Thread & Bound & Top).
  fold anchor in Stack,Thread,Bound,Top. rewrite <- Shift in Stack,Thread,Bound,Top.
  assert (Bytes : bytes anchor = bytes (entry c)) by (rewrite Shift; reflexivity).
  unfold callers_linked in Links. rewrite Stack,Thread,Top in Links. rewrite Thread,Bound in Limit.
  assert (Suffix : SelectSuspended.call_suffix lf).
  { change (Forall2 (SelectSuspended.caller md rt u) ((lf,pd)::lc_callers l) ls) in Count.
    inversion Count as [|? ? ? ? First _]. exact (proj1 (proj2 First)). }
  assert (Now : SelectSavedReturn.continuation w md os rt a outer parent c l before lf (lowered x) rc n ws site u).
  { pose proof (proj1 (SelectSavedReturn.apart w md os rt a outer parent c l before lf (lowered x) rc n ws site Ready _ Cont)) as Order.
    unfold saved,SelectSavedReturn.continuation in Cont. unfold SelectSavedReturn.continuation.
    do 15 (destruct Cont as [H Cont]; split; [exact H|clear H]).
    intros z Z. rewrite <- Bytes. eapply suspended_stack; [exact Chain|lia]. }
  assert (Reads : located_operands (layout_of md) ret).
  { destruct Program as (V & Plain & Keep & Env). destruct Path as (tick & init & first & Negative & Start & Reach).
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ V Plain Keep (proj1 Env)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Start
      (SelectTyped.typed_call w md V ge outer tick init first Env Ready Negative Start) ret Reach). }
  destruct (SelectEndLocals.end_locals w md ge outer g st child_locals ((lf,pd)::lc_callers l) label [] j m fuel u p r K
    Program Ready Path Plan Alloc Empty Local Excluded) as [[_ Rows] Release].
  destruct (Release u (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap)) as (after & Pop & History & Gone).
  assert (Refund : balance w allow outer lf (lc_callers l) after).
  { unfold balance in *. destruct allow.
    - exact (SelectBank.pop_spare w outer child_locals _ m after Bank Pop).
    - destruct Bank as [NoFrames Credit]. inversion NoFrames; subst. split; [assumption|].
      exact (SelectBank.resume _ _ _ _ (SelectBank.refund w outer child_locals m after Credit Pop)). }
  destruct (SelectSavedReturn.finish w md os rt a outer parent c l before lf (lowered x) rc n ws site Ready ge
    p r blk sent K ro arrays m st child_locals pd label left right fuel u hs label next Now (proj1 Program) G
    Plan Alloc Buf Block Row Jump State Exit Links Back Reads Heap Live)
    as (vals & t & events & target & Step & Run & PC & Delivered & Reply & Paid & _ & Restored & Source).
  exists after,t,events,target. split; [exact Pop|]. split; [exact Run|]. split; [exact PC|].
  split.
  { intro current. pose proof Now as (_ & Caller & Old & _ & _ & P & R & Fr & N & Small & Packet & _ & _ & _ &
      (start & rest' & Passed & Entered & _) & _).
    destruct (SelectBufferCall.from_caller w md outer c rt rc n ws (call_machine parent) before start l _ (lowered x)
      Ready Caller Old P R Fr Small Passed Entered Packet N) as (Loan & Th & Lim & Bounds & _).
    assert (Upper : forall i, SelectBuffer.area c n i -> (i < stack (call_machine outer))%Z)
      by (intros i I; exact (proj2 (Bounds _ I))).
    pose proof (body_frame _ _ _ _ _ State) as Frame.
    pose proof (eq_trans (SelectBufferWrapped.raw u) (proj1 Frame)) as Raw.
    destruct (SelectBufferStep.evaluate md outer c rt p r n u (proj1 Program) G Plan Alloc Buf Th Lim
      blk sent Block Row ge K ro arrays m st child_locals _ label left right fuel Jump State Reads w _ _
      (SelectBufferWrapped.normalized u) Raw Ready Heap Live Exit Loan Upper)
      as (_ & _ & ks & zs & (_ & _ & Words & _) & _).
    assert (SmallRow : (n <= 4)%Z).
    { pose proof (ResultRow.plan_return _ _ _ Plan) as Protocol. rewrite Buf in Protocol.
      destruct (proj1 (ResultRow.large_result _ _ _ (proj1 Program) G) Protocol) as (ty & _ & [H|[H|[H|[]]]]);
        injection H as <- <-; lia. }
    pose proof (SelectBuffer.placement _ _ _ Loan) as Place. pose proof (proj1 (packet_range n (incoming_words c))).
    specialize (Upper (base c + 8 + 8*n - 1)%Z ltac:(unfold SelectBuffer.area,SetjmpResult.space; lia)).
    refine (SelectSavedEpilogue.epilogue a outer (layout_of md) current r (entry c) u ltac:(split; lia) Exit
      (proj1 (SelectBufferPreserve.isolated _ _ _ _ _ (proj1 Program) G Plan Alloc)) (base c) n ltac:(lia) _
      Frame Th _ sent zs label next (SelectSavedCall.reached _ _ _ _ _ _ _ (proj1 Program) G Plan Alloc Buf Frame)
      Words (ResultExit.row_length _ _ _ (proj1 Program) G Plan n Buf _ _ Block Row)).
    intros i I. apply (SelectBufferCall.mapped_stack _ _ _ Ready _ _ Back). specialize (Bounds _ I). lia. }
  exact (SelectSavedContinue.ordinary a mode result outside w md ge allow outer parent c l before n u t
    (SelectRuntime.function_lower w) K ro m target vals rs args idx payload reads tag ch (lc_frame ret) fuel after r
    x block eb b pre group post off locals arrays Built X G Act B E Aligned Prefix Pick Head Call Lower
    Program Ready External Origin Now Links Limit Delivered Paid Reply Restored Source Step Pop Path Replay Gone Neg Refund
    Suffix Parent Nest Origins Back (ex_intro _ p (conj Plan Alloc)) (body_frame _ _ _ _ _ State) Exit Heap Older Slots Lock
    (Rows after Pop) History).
Qed.

(** The running frame supplies the saved call and its copy instructions.
    We recover the loan from the parent's frame and the actual argument
    packet. The child need not keep a second return invariant. *)
Theorem resume {rt os} (a : addresses rt (output_lines os)) (mode : routing a)
    (result : FileCall.exit_contract) (outside : OpenIR.effect) w md ge allow
    outer base g lf rs cs n u m fuel p r blk sent st child_locals label left right hs next :
  let j := JRets [left;right] in
  let ret := at_inst g st child_locals ((lf,mkPending (CTuple rs) None)::cs) label [] j m fuel in
  force_pieces (module_code_allocated md) = Some os -> In (IFunc g) md -> In P (map snd rs) ->
  lower_function (module_symbols md) g = Some p -> allocated_context (module_symbols md) g p = Some r ->
  pl_return p = Buffer n -> In blk (pl_blocks p) -> pb_jump blk = PReturnBuffer sent ->
  lower_jump (fn_ret g) (Buffer n) j = PReturnBuffer sent ->
  SelectRuntime.origin_links w rt -> program_ok md ge -> SelectRuntime.ready w md outer ->
  returns_outside a outer /\ services mode w md outer ->
  (exists pc, label_pc (output_lines os) (call_label outer) = Some pc) ->
  reached md ge outer ret -> LocatedReplay.replay md ge outer ret -> backed outer u ->
  frame_ready ret -> active_frame w md os a outer base ret u -> SelectRetained.resident w md outer ret u ->
  SelectLocalState.live w md outer ret u -> balance w allow outer (lc_frame ret) (lc_callers ret) m ->
  exists m' t events target pc, invalidate_locals child_locals m = Some m' /\
    run_from rt hs (rpjump_lines r label next (PReturnBuffer sent)) 0%Z None u = Some (Returned target,t,events) /\
    line_at a target = Some pc /\
    (forall current, SelectSavedEpilogue.path a outer (layout_of md) current
      (rpjump_lines r label next (PReturnBuffer sent)) u) /\
    run_by mode (OutsideStep:=outside) FileCall.owned result ge (layout_of md) (cuts os md)
      (region_post m' (rep os md (inv_by w md os a ge allow mode))) outer false ret pc t.
Proof.
  intros j ret Built G Ptr Plan Alloc Buf Block Row Jump Origins Program Ready External Origin Path Replay Back
    Control Frame Roots Local Bank.
  destruct (recover a w md outer base g lf rs cs Ptr (continuation _ _ _ _ _ _ _ _ Frame))
    as (k & Protocol & c & pc & parent & before & l & x & v & ls & args & dest & PC & _ & Low & Ctx & _ & Old &
      Fn & Pending & Callers & Caller & Borrow & Map & Live & Framed & [N Small] & Packet & Passed & Push & Anchor &
      Room & Susp & Place & Nest & Site).
  rewrite (ResultRow.plan_return _ _ _ Plan),Buf in Protocol. injection Protocol as <-.
  injection Pending as <-. subst g cs pc base.
  destruct Site as (idx & tag & ch & payload & reads & block & eb & b & pre & group & post & off & Saved & X & Act &
    B & E & Aligned & Prefix & Pick & Head & Call & Lower).
  assert (Same : lf_fn lf = lf_fn (lc_frame l)) by (rewrite Saved,Caller; reflexivity).
  assert (Store : lf_store lf = lf_store (lc_frame l)) by (rewrite Saved; reflexivity).
  rewrite Same in Low,Ctx,Old.
  set (rc := context x) in *. set (ws := fast_args args) in *.
  set (site := start os x + length (SelectSavedSend.setup rc n ws)).
  change (call_machine c = push_address v (address_of a (S site))) in Push.
  assert (Entered : enters v (call_machine c)) by (rewrite Push; now apply entered).
  destruct (SelectBufferCall.from_caller w md outer c rt rc n ws (call_machine parent) before v l _ (lowered x)
    Ready Old Map Low Ctx Framed Small Passed Entered Packet N) as (Loan & Thread & _).
  assert (Return : line_at a (caller_pc (call_machine c)) = Some (S site)).
  { rewrite Push. unfold caller_pc. rewrite <- (proj1 (taken_facts (push_address v (address_of a (S site))))),
      <- (proj1 (SelectSavedMap.anchor v (address_of a (S site)))). exact PC. }
  assert (Cont : SelectSavedReturn.continuation w md os rt a outer parent c l before lf (lowered x) rc n ws site (entry c)).
  { unfold SelectSavedReturn.continuation. do 14 (split; [assumption|]). split; [exists v,ls; auto|auto]. }
  rewrite Saved in Cont. subst lf.
  destruct (dispatch a mode result outside w md ge allow outer parent c l before n u m rs args idx payload reads tag ch fuel
    x block eb b pre group post off (lf_locals (lc_frame l)) v p r blk sent st child_locals label left right hs next
    Built X G Act B E Aligned Prefix Pick Head Call Lower Push Live Nest Plan Alloc Buf Block Row Jump Origins Program Ready
    External Origin Path Replay Back Control ltac:(destruct Frame; constructor; assumption) Roots Local Bank)
    as (after & t & events & target & Done).
  now exists after,t,events,target,(S site).
Qed.
