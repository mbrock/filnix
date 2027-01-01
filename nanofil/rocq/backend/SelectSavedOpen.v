(** A buffered entry pushes the old frame pointer before moving the
    thread and result address. The register moves leave the stack alone.
    After the limit test the ordinary prologue proof can therefore use
    the shifted machine as its starting point. *)
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditEffect Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler
  Amd64StaticUsesLines Amd64Survives Amd64File Located LocatedAllocation Gimso SelectRep
  SelectFile SelectFragment SelectEntry Amd64Xmm ResultArea ResultExit SelectBuffer.
From Backend Require Import Amd64EmitFrame Amd64Labels Amd64EmitListing SelectTerms.
From Backend Require Amd64EmitSetup SelectSavedBuffer SelectSavedCall SetjmpExit ResultRow.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module B := SelectSavedBuffer.

Section Prefix.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig).

Local Ltac simplify :=
  unfold effective_address; cbn [bytes mapped set_bytes set_flags set_reg address_base address_displacement];
  repeat first [rewrite get_set_reg_other by congruence | rewrite get_reg_set_flags |
    rewrite get_reg_set_bytes | rewrite get_set_reg_same by easy | rewrite wrap_wrap];
  try change (operand_size S64) with 8;
  repeat match goal with |- context [wrap S64 ?p] =>
    rewrite (wrap_small S64 p) by (first [apply get_reg_range | apply read_at_range | lia]) end.

Local Ltac run op :=
  lazymatch goal with |- fragment _ _ _ _ _ _ (Ins ?name ?z ?args :: _) ?pc _ ?u =>
    split;
    [exists (Basic op); split; [reflexivity|]; intros addr width need Touch;
      rewrite file_attempted_basic in Touch;
      first [discriminate Touch | injection Touch as <- <- <-; left;
        unfold FileCall.owned,stack_slack,limit,tls,stack; cbn [call_machine B.view]; unfold B.moved; simplify;
        first [left; intuition (try discriminate; lia) | right; left; intuition (try discriminate; lia)]]|
     let h := fresh "h" in intro h; unfold file_step; cbn [local_call extra_decode helper_form is_ret];
     rewrite (audit_decode_sound rt h (Ins name z args) op u eq_refl);
     cbn [audit_step Amd64Step.step source_value binary_writes binary_value compare_size compare_flags];
     try match goal with |- context [if accessible ?sz ?p ?v then _ else _] =>
       let M := fresh "Mapped" in assert (M : accessible sz p v = true) by
         (apply all_mapped_spec; intros i Hi; change (0 <= i < 8) in Hi; simplify;
          match goal with H : forall p, _ -> mapped (call_machine c) p = true |- _ => apply H; lia end);
       rewrite M; clear M end;
     cbn [advance_file next_pc resume_pc option_map]]
  end.

Local Ltac stay := exists l; split; [apply rt_refl|]; left; split; [reflexivity|].

(** The two memory accesses are the push below RSP and the read of
    the limit through the original RSI. The frame's separation from
    the thread ensures that the push cannot change the comparison. *)
Theorem checked_prefix {result : FileCall.exit_contract} rc pl n post tail pc :
  let s := entry c in let f := call_function c in
  pl_return pl = Buffer n -> 0 <= depth rc -> fits_signed S32 (depth rc) = true ->
  depth rc + 8 <= stack s -> stack s + 8 <= size_modulus S64 -> tls s + 24 <= size_modulus S64 ->
  limit s - stack_slack + 8 <= stack s ->
  (tls s + 24 <= stack s - 8 \/ stack s + 8 <= tls s) ->
  (forall x, (stack s - 8 <= x < stack s \/ tls s <= x < tls s + 8) -> mapped s x = true) ->
  (forall u, limit s < stack s - 8 - depth rc -> opened rc s u -> fragment result a (B.view c) ge lo post tail (7 + pc) l u) ->
  fragment result a (B.view c) ge lo post (firstn 7 (rentry_lines rc (entry_plan f pl)) ++ tail)
    pc l (call_machine c).
Proof.
  intros s f Large Pos Fits Room High Top Enough Apart Map Rest.
  assert (Ret : pl_return (entry_plan f pl) = Buffer n).
  { unfold entry_plan,share_param_lowers. destruct (shared_flights f); exact Large. }
  destruct (taken_facts (call_machine c)) as (Sp & Th & Bp & Bytes & Maps).
  unfold s,entry,limit in Room,High,Top,Enough,Apart,Map.
  rewrite Sp in Room,High. rewrite Th in Top. rewrite Sp,Th,Bytes in Enough. unfold stack_slack in Enough.
  rewrite Sp,Th in Apart. rewrite Sp,Th,Maps in Map. unfold stack in *.
  pose proof (get_reg_range S64 RSI (call_machine c)) as Thread.
  unfold rentry_lines. rewrite Ret. cbn [entry_regs_shift firstn app]. unfold ins,ins0. fold (depth rc).
  run Push. stay. simplify.
  run (Ordinary (IMov S64 (SReg RSP) RBP)). stay. simplify.
  pose proof (Amd64EmitSetup.decode_reservation _ Fits) as Decode.
  assert (File : file_decode code (ins "sub" "q" [imm (depth rc);reg "rsp"]) =
    Some (Basic (Ordinary (IBinary BSub S64 (SImm (depth rc)) RSP)))).
  { change (file_decode code (ins "sub" "q" [imm (depth rc);reg "rsp"])) with
      (option_map Basic (audit_decode (ins "sub" "q" [imm (depth rc);reg "rsp"])) ). now rewrite Decode. }
  split; [eexists; split; [exact File|intros p k r T; rewrite file_attempted_basic in T; discriminate]|]. intro hsub.
  unfold file_step. cbn [local_call extra_decode helper_form is_ret].
  rewrite (audit_decode_sound rt hsub _ _ _ Decode). cbn [audit_step Amd64Step.step source_value
    binary_writes binary_value advance_file next_pc resume_pc option_map]. stay. simplify.
  run (Ordinary (IMov S64 (SReg RDI) RAX)). stay. simplify.
  run (Ordinary (IMov S64 (SReg RSI) RDI)). stay. simplify.
  let op := eval vm_compute in (audit_decode (ins "cmp" "q" [reg "rsp";mem thread_stack_limit "rdi"])) in
  lazymatch op with Some ?base => run base end. stay. simplify.
  run Overflow.
  match goal with |- context [if ?condition then _ else _] => destruct condition eqn:Safe end.
  { exact I. }
  stay. apply Rest.
  { unfold condition_holds in Safe. erewrite flags_set_flags_defined in Safe by reflexivity.
    rewrite Z.add_0_r, read_write_at_apart in Safe by (cbn; lia).
    apply Bool.negb_false_iff,Z.ltb_lt in Safe. unfold s,entry,limit,stack. rewrite Sp,Th,Bytes. exact Safe. }
  constructor; try reflexivity; unfold pushed,at_slot,stack,s,entry,taken; intros;
    try match goal with r : gpr |- _ => destruct r; try contradiction end; simplify; reflexivity.
Qed.

Lemma prefix {result : FileCall.exit_contract} rc pl n post tail pc :
  let s := entry c in let f := call_function c in
  pl_return pl = Buffer n -> 0 <= depth rc -> fits_signed S32 (depth rc) = true ->
  depth rc + 8 <= stack s -> stack s + 8 <= size_modulus S64 -> tls s + 24 <= size_modulus S64 ->
  limit s < stack s - 8 - depth rc ->
  (tls s + 24 <= stack s - 8 \/ stack s + 8 <= tls s) ->
  (forall x, (stack s - 8 <= x < stack s \/ tls s <= x < tls s + 8) -> mapped s x = true) ->
  (forall u, opened rc s u -> fragment result a (B.view c) ge lo post tail (7 + pc) l u) ->
  fragment result a (B.view c) ge lo post (firstn 7 (rentry_lines rc (entry_plan f pl)) ++ tail)
    pc l (call_machine c).
Proof.
  intros s f Ret Pos Fits Room High Top Enough Apart Map Rest.
  exact (checked_prefix rc pl n post tail pc Ret Pos Fits Room High Top
    ltac:(fold s; unfold stack_slack; lia) Apart Map (fun u _ => Rest u)).
Qed.
End Prefix.

(** The loan supplies the stack arguments, and the admission bound
    rules out the overflow branch. The argument moves then save the
    destination from the original call, even if they reuse RAX. *)
Theorem emitted {rt code} (a : addresses rt code) {result : FileCall.exit_contract}
    T lend md c n K ro pl rc im ge lo pc l :
  let f := call_function c in let s := entry c in
  admit T lend md c n K ro -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc -> fits_signed S32 (depth rc) = true ->
  (forall name, In name (symbolic_labels (allocated_tail f pl rc)) -> exists p, symbol_address rt name = Some p) ->
  B.image_for f pl rc = Some im -> B.checked rc im = true ->
  fragment result a (B.view c) ge lo (fun dst next v => dst = None /\ next = l /\
    mapped v = mapped s /\ untouched s v /\ frame rc s v /\ SetjmpExit.returns_at rc s v (base c))
    (rentry_lines rc (entry_plan f pl)) pc l (call_machine c).
Proof.
  intros f s Admit Low Alloc Fits Names Run Test.
  destruct (shape _ _ _ _ _ _ _ Admit) as (ks & _ & Large).
  assert (Count : 0 <= n) by (destruct Large as [E|[E|[E|[]]]]; injection E; lia).
  destruct Admit as (V & Member & _ & Loan & _ & _ & _ & p & r & auth & Plan & Context & Ret & _ & Place & Room & Back & _).
  fold f in Plan,Context. assert (p = pl) by congruence. subst p. assert (r = rc) by congruence. subst r.
  set (w := World s (call_memory c) ro auth).
  set (bound := bounds (from_plan pl (rc_cx rc))).
  assert (Space : frame_space T bound w) by (split; [exact Place|now split]).
  pose proof (call_extent _ _ Place) as Size. pose proof (call_apart _ _ Place) as Apart.
  change (8 <= depth rc + 8 + 16 <= stack s) in Size.
  change (tls s + 24 <= stack s - (depth rc + 8 + 16) \/ stack s + 8 <= tls s) in Apart.
  change (limit s < stack s - (depth rc + 8 + 16) + 16) in Room.
  destruct (base_bounds _ _ (context_frame _ _ _ _ _ V Member Low Alloc)) as [Cnt Base].
  fold (depth rc) in Base. assert (Pos : 0 <= depth rc) by lia.
  assert (Inputs : entry_inputs (call_function (B.view c)) s).
  { change (entry_inputs (B.shifted f) s). unfold entry_inputs. rewrite (B.locations f n).
    intros i [Bad|I]; [discriminate|]. destruct (below_result _ _ _ _ Loan I) as [Nat End].
    pose proof (ceiling _ _ _ Loan). fold s in End. split; [exact Nat|]. split; [lia|].
    intros x Inside. apply (SelectBuffer.readable _ _ _ Loan). fold s. lia. }
  rewrite <- (firstn_skipn 7 (rentry_lines rc (entry_plan f pl))).
  apply (prefix a c ge lo l rc pl n _ _ pc Ret Pos Fits ltac:(fold s; lia) (call_top _ _ Place)
    (call_thread_top _ _ Place) ltac:(fold s; lia) ltac:(fold s; lia)).
  - intros x X. destruct Back as (_ & _ & Map). apply Map.
    change (limit s - stack_slack <= x < stack s + 8 \/ tls s <= x < tls s + 24).
    fold s in X. unfold stack_slack. lia.
  - intros u Open. pose proof (SelectSavedCall.start rt rc c pl n im u lend Ret Count Loan Pos
      ltac:(fold s; lia) (call_top _ _ Place) (call_thread_top _ _ Place) ltac:(fold s; lia) Names Run Test Open) as Moves.
    apply preserve_caller in Moves.
    + apply (incoming_steps a (B.view c) ge lo l w rc bound eq_refl Space eq_refl Inputs _ _ _ _ _ Moves).
      * exact (opened_map _ _ _ Open).
      * intros v [Done Keep] Map. exact (conj eq_refl (conj eq_refl (conj Map (conj Keep Done)))).
    + change (limit s - stack_slack <= at_slot s (depth rc)). unfold stack_slack,at_slot. lia.
    + change (untouched s u). intros x High _. rewrite (opened_bytes _ _ _ Open).
      unfold pushed. apply write_bytes_outside. cbn. unfold stack_slack in High. fold s. lia.
Qed.
