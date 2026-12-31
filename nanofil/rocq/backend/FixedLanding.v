(** The adapter calls the address in the first word of the function
    object. The loader and the compiler must agree on the fast label
    and on the stack frame that the callee will check. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditWorld Amd64AuditInterface Amd64AuditOperand
  Amd64StaticUsesLines Gimso SelectTerms SelectRep SelectRuntime SelectImport SelectCrossEdge
  FunctionImage SelectGenericEntry SelectGenericRead.
From Backend Require SelectPollStep SelectHomes SelectRetained BufferBody BufferEntry FixedActivation FixedSender.
Local Open Scope Z_scope.

(** The fast interface uses the context that the allocator chose for
    this function. The argument check excludes a return through memory. *)
Lemma interface_at sy f pl rc tag need ws res :
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  setjmp_func f = false -> BufferEntry.result_ok (fn_ret f) = true ->
  Abi.public_object f = Some (FastAndGeneric tag need ws res) ->
  function_interface sy f = Some (from_plan pl (rc_cx rc)) /\
  symbol (from_plan pl (rc_cx rc)) = impl_symbol tag (name_text (fn_name f)) /\
  stack_depth (bounds (from_plan pl (rc_cx rc))) = SelectRep.depth rc + 8 + 16.
Proof.
  intros Plan Ctx Plain Kind Obj.
  assert (Sig : pl_sig pl = tag /\ pl_return pl = Registers).
  { unfold Abi.public_object in Obj. cbn zeta in Obj. destruct (Abi.adapter_return _); [|discriminate].
    destruct (variadic_func f); [discriminate|]. destruct (Abi.signature _ _) eqn:S; [|discriminate].
    destruct (Z.eqb _ _); [discriminate|]. injection Obj as <- _ _ _.
    assert (Ret : Abi.return_protocol (fn_ret f) = Some Registers).
    { destruct (fn_ret f) as [k| | |]; try destruct k; try discriminate; reflexivity. }
    unfold Abi.lower_function in Plan. rewrite S,Ret in Plan.
    repeat match type of Plan with context [match ?e with Some _ => _ | None => _ end] =>
      destruct e; [|discriminate] end. injection Plan as <-. now split. }
  destruct Sig as [Tag Ret]. split.
  - unfold function_interface,selected_emitter. now rewrite Plan,Ret,Plain,Ctx.
  - cbn [from_plan symbol]. rewrite Tag,(SelectPollStep.context_name _ _ _ _ Plan Ctx). now split.
Qed.

(** Loading the arguments changes only private stack bytes. The object
    still names this file's fast label, so the call emits no crossing. *)
Lemma landing {count} (files : Fin.t count -> file) locate relocate i w c how tag need ws res h t :
  let A := files i in let s := call_machine c in let f := call_function c in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  FixedActivation.target w A c -> FixedActivation.fixed_ready w (program A) c how -> honest w (rt A) ->
  Abi.public_object f = Some (FastAndGeneric tag need ws res) ->
  installed (ready_bank c s need h) t pop ->
  exists pc, label_pc (code A) (impl_symbol tag (name_text (fn_name f))) = Some pc /\
    accessible S64 (get_reg S64 RSI t) t = true /\ line_at (addr A) (word_at t (get_reg S64 RSI t)) = Some pc /\
    foreign files locate relocate i fast_line t = None.
Proof.
  intros A s f pop (Lower & q & _ & Headers & pl & Plan & rc & Ctx & _) Ready Honest Obj
    (Size & _ & Pos & Map & Keep & Outside).
  pose proof Ready as ((_ & Room) & site & xs & (_ & Fixed & _ & Body & Stable & _) & _).
  pose proof (Room _ _ Plan Ctx) as Bound. fold s f pop in Bound.
  pose proof (proj1 (proj2 (proj2 (FixedSender.bounds _ _ _ _ Ready)))) as Base. fold s in Base.
  assert (SP : stack (ready_bank c s need h) = stack s - 8).
  { change (wrap S64 (wrap S64 (stack s - 8)) = stack s - 8).
    rewrite wrap_wrap,wrap_small; [reflexivity|pose proof (get_reg_range S64 RSP s); unfold stack in *; lia]. }
  assert (Change : private_change s s t).
  { intros x Out. split; [|exact (f_equal (fun g => g x) Map)]. rewrite Outside by lia.
    change (write_at S64 (bytes s) (stack s - 8) (get_reg S64 RBX s) x = bytes s x).
    apply write_bytes_outside. cbn; lia. }
  pose proof (proj1 (SelectRetained.entry_stable _ _ _ Stable _ _ _ (BufferBody.memory_at_entry _ _ _ Body) Change)) as Hist.
  destruct (proj2 Headers Fixed) as (sg & n & args & r & pc & Public & Label & Row & Line).
  fold f in Public. rewrite Obj in Public. injection Public as <- _ _ _.
  destruct (linked_fast _ _ Honest _ _ _ Row) as (b & generic & Pin & _ & _ & Read).
  rewrite Lower in Pin. injection Pin as <-. destruct (Read _ _ Hist) as (Access & Word & _).
  assert (BaseReg : get_reg S64 RSI t = get_reg S64 RSI s) by (rewrite Keep by (cbn; intuition discriminate); reflexivity).
  exists pc. split; [exact Label|]. rewrite BaseReg. split; [exact Access|]. fold s in Word.
  split; [now rewrite Word|]. unfold foreign,destination,FunctionImage.lookup.
  assert (Decode : file_decode (code (files i)) fast_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
  rewrite Decode. unfold effective_address. cbn [address_base address_displacement].
  rewrite Z.add_0_r,wrap_small by apply get_reg_range. fold A. fold s in Access. rewrite BaseReg,Access,Word,Line.
  now destruct (Fin.eq_dec i i).
Qed.
