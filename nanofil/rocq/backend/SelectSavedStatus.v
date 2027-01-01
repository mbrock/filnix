(** The caller releases its argument packet before testing the result.
    A zero byte starts the copies. Any other byte sends control to the
    exception handler with the result buffer still on the stack. *)
From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Plan Abi Layout EmitObject Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditCompiler Amd64File Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment
  SelectTerms SelectStack SelectCall SelectRelease SelectReservation ResultArea SelectBuffer.
From Backend Require SelectBufferCall SelectSavedReturn SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition test := ins "cmp" "b" [imm 0;mem 0 "rsp"].
Definition branch exc := ins0 "jne" [sym exc].
Definition checked h v := set_flags h (binary_flags BCmp S8 (read_at S8 (bytes v) (stack v)) 0) v.

Section Status.
Context {rt code} (a : addresses rt code).

(** The audit names the same byte whether or not the processor can
    read it. No other byte of the result needs to be mapped yet. *)
Lemma compare h pc v :
  let op := Basic (CompareMemory ByteZero (mkAddress RSP 0)) in
  file_decode code test = Some op /\ attempted op v = Some (stack v,1,Read) /\
  file_step a h pc test v = if mapped v (stack v) then Some (Go (S pc),checked h v) else None.
Proof.
  intro op. assert (Addr : effective_address (mkAddress RSP 0) v = stack v).
  { unfold effective_address. rewrite Z.add_0_r,wrap_small by apply get_reg_range. reflexivity. }
  split; [reflexivity|]. split.
  - rewrite <- Addr. reflexivity.
  - unfold file_step. cbn [test ins local_call extra_decode helper_form is_ret].
    rewrite (audit_decode_sound rt h test (CompareMemory ByteZero (mkAddress RSP 0)) v eq_refl).
    cbn [audit_step compare_size compare_flags]. rewrite Addr.
    unfold accessible. cbn [size_bytes all_mapped]. rewrite andb_true_r.
    destruct (mapped v (stack v)); reflexivity.
Qed.

Lemma choose h k pc v exc :
  let t := checked h v in
  file_step a k pc (branch exc) t =
    if read_at S8 (bytes v) (stack v) =? 0 then Some (Go (S pc),t)
    else option_map (fun j => (Go j,t)) (label_pc code exc).
Proof.
  intro t. unfold file_step. cbn [branch ins0 local_call extra_decode helper_form is_ret].
  rewrite (audit_decode_sound rt k (branch exc) (Jump (Some CondNE) exc) t eq_refl).
  cbn [audit_step advance_file next_pc condition_holds].
  change (flags t ZF) with (wrap S8 (read_at S8 (bytes v) (stack v) - 0) =? 0).
  rewrite Z.sub_0_r,wrap_small by apply read_at_range.
  destruct (read_at _ _ _ =? 0); reflexivity.
Qed.

Lemma fallthrough v exc h : mapped v (stack v) = true -> read_at S8 (bytes v) (stack v) = 0 ->
  passes a [test;branch exc] v (checked h v).
Proof.
  intros Map Zero. destruct (compare h O v) as (Decode & _ & Step). rewrite Map in Step.
  econstructor; [exact Decode|exact Step|].
  pose proof (choose h h (S O) v exc) as Skip. rewrite Zero in Skip.
  eapply passes_cons with (op:=Basic (Jump (Some CondNE) exc)) (v:=checked h v) (pc:=S O) (h:=h);
    [reflexivity|exact Skip|constructor].
Qed.

(** The emitted branch skips every copy on the exceptional path.
    That path needs a label and a postcondition only if the byte is
    nonzero. Both continuations see the flags from the comparison. *)
Theorem status {result : FileCall.exit_contract} outer ge lo post pc l v exc tail :
  mapped v (stack v) = true -> FileCall.owned outer (lc_mem l) v (stack v) 1 Read ->
  (forall h, read_at S8 (bytes v) (stack v) = 0 ->
    fragment result a outer ge lo post tail (S (S pc)) l (checked h v)) ->
  (forall h, read_at S8 (bytes v) (stack v) <> 0 ->
    exists j, label_pc code exc = Some j /\ post (Some (Named exc)) l (checked h v)) ->
  fragment result a outer ge lo post (test::branch exc::tail) pc l v.
Proof.
  intros Map Own Normal Exceptional. split.
  - destruct (compare (fun _ => false) pc v) as (Decode & Attempt & _).
    eexists. split; [exact Decode|]. intros p n need T. rewrite file_attempted_basic,Attempt in T.
    injection T as <- <- <-. now left.
  - intro h. pose proof (proj2 (proj2 (compare h pc v))) as Step. rewrite Map in Step.
    rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|]. split.
    + exists (Basic (Jump (Some CondNE) exc)). split; [reflexivity|].
      intros p n need T. rewrite file_attempted_basic in T. discriminate.
    + intro k. rewrite (choose h k (S pc) v exc). destruct (read_at _ _ _ =? 0) eqn:Zero.
      * exists l. split; [apply rt_refl|]. left. split; [reflexivity|]. now apply Normal,Z.eqb_eq.
      * apply Z.eqb_neq in Zero. destruct (Exceptional h Zero) as (j & Label & Done).
        rewrite Label. exists l. split; [apply rt_refl|]. right. now exists (Named exc).
Qed.
End Status.

Definition suffix rc n ws ks := stack_release (packet n ws) ++ rfast_result rc (Buffer n) (ChSlots ks) ++
  [ins "add" "q" [imm (buffer_bytes n);reg "rsp"]].
Definition copies rc n ks := rbuffer_slot_copies_acc rc ks eight [] ++
  [ins "add" "q" [imm (buffer_bytes n);reg "rsp"]].

(** The split uses the same argument setup and call as the file run.
    The return PC points to the suffix even when the packet is empty. *)
Lemma emitted rc b idx g tag n ws ks :
  flat_map (raction_lines rc b idx) [AOrigin; AReserveResult (Buffer n);
    AInvoke (TImplementation g tag) (Buffer n) ws; AResult (Buffer n) (ChSlots ks); AReleaseResult (Buffer n)] =
  (ins "sub" "q" [imm (buffer_bytes n);reg "rsp"] :: area_setup rc n ws) ++
    [area_call g tag] ++ suffix rc n ws ks.
Proof. apply direct_lines. Qed.

(** The return pops the address and leaves the argument packet below
    the result. Releasing it exposes the byte at the original buffer
    address. The exceptional path does not need a result payload. *)
Theorem resume {rt code} (a : addresses rt code) {result : FileCall.exit_contract}
    outer ge lo post pc l t rc n ws ks b :
  let pop := packet n ws in let exc := special_label (rc_cx rc) "exc" in
  let after := S (S (pc + List.length (stack_release pop))) in
  0 <= pop <= stack_slack - 16 -> wrap S64 (stack t + pop) = b -> mapped t b = true ->
  limit (call_machine outer) - stack_slack <= b < stack (call_machine outer) + 8 ->
  (forall h k, let v := released pop h t in read_at S8 (bytes t) b = 0 -> stack v = b ->
    passes a [test;branch exc] v (checked k v) ->
    fragment result a outer ge lo post (copies rc n ks) after l (checked k v)) ->
  (forall h k, let v := released pop h t in read_at S8 (bytes t) b <> 0 -> stack v = b ->
    exists j, label_pc code exc = Some j /\ post (Some (Named exc)) l (checked k v)) ->
  fragment result a outer ge lo post (suffix rc n ws ks) pc l t.
Proof.
  intros pop exc after Room Base Map Range Normal Exceptional.
  apply (release_step a outer ge lo post pc l t pop (test::branch exc::copies rc n ks) Room).
  intro h. set (v := released pop h t).
  assert (SP : stack v = b) by (unfold v; now rewrite released_stack by lia).
  assert (M : mapped v (stack v) = true) by (unfold v in *; now rewrite SP,released_map).
  apply status; [exact M| | |].
  - left. rewrite SP. split; [lia|]. split; [lia|discriminate].
  - intros k Clear. apply (Normal h k); [|exact SP|now apply fallthrough].
    unfold v in Clear,SP. now rewrite SP,released_bytes in Clear.
  - intros k Raised. apply (Exceptional h k); [|exact SP].
    unfold v in Raised,SP. now rewrite SP,released_bytes in Raised.
Qed.

(** The comparison changes flags, which no home or link reads. The
    projected parent therefore has the same chain and homes when we
    start the copies as it had just after releasing the packet. *)
Definition projected md outer parent l lf rc n v := forall k,
  let z := released (buffer_bytes n) k v in
  (exists ls, chain md (call_machine outer) (lc_callers l) (call_machine parent) z ls) /\
  body (function_placement (module_symbols md) (lf_fn lf)) rc (call_machine parent) (refresh (lf_store lf) z) z.

Lemma project md outer parent l lf rc n v h : projected md outer parent l lf rc n v ->
  projected md outer parent l lf rc n (checked h v).
Proof.
  intros Prev k. destruct (Prev k) as ((ls & Chain) & Homes & Frame).
  split.
  - exists ls. eapply chain_above; [exact Chain|]. intros. now rewrite !released_bytes.
  - unfold released in *. destruct (buffer_bytes n >? 0); constructor; assumption.
Qed.

Section Saved.
Context {rt os} (a : addresses rt (output_lines os)) {result : FileCall.exit_contract}
  (w : SelectRuntime.world) (md : Syntax.module) (outer parent c : function_call)
  (l : lconfig) (before : machine) (lf : lframe) (caller : plan) (rc : rctx)
  (n : Z) (ws : list Plan.word) (site : nat) (u : machine).
Hypothesis Ready : SelectRuntime.ready w md outer.
Hypothesis Cont : SelectSavedReturn.continuation w md os rt a outer parent c l before lf caller rc n ws site u.
Let pop := packet n ws.
Let exc := special_label (rc_cx rc) "exc".
Let after := S (S (S site + List.length (stack_release pop))).

(** The saved call supplies the packet size and the original loan.
    Backing at return suffices for the status read, even when the
    child did not write any result words. *)
Theorem saved ge lo post at_return t ks :
  backed outer t -> stack t = wrap S64 (stack (entry c) + 8) ->
  (forall h k, let v := released pop h t in read_at S8 (bytes t) (base c) = 0 -> stack v = base c ->
    passes a [test;branch exc] v (checked k v) ->
    fragment result a outer ge lo post (copies rc n ks) after at_return (checked k v)) ->
  (forall h k, let v := released pop h t in read_at S8 (bytes t) (base c) <> 0 -> stack v = base c ->
    exists j, label_pc (output_lines os) exc = Some j /\ post (Some (Named exc)) at_return (checked k v)) ->
  fragment result a outer ge lo post (suffix rc n ws ks) (S site) at_return t.
Proof.
  intros Back SP Normal Exceptional.
  destruct Cont as (_ & State & Old & _ & _ & Plan & Alloc & Fr & N & Small & Packet & Loan & _ & _ &
    (v & ls & Passed & Entered & _) & _).
  destruct (SelectBufferCall.from_caller w md outer c rt rc n ws (call_machine parent) before v l _ caller
    Ready State Old Plan Alloc Fr Small Passed Entered Packet N) as (_ & _ & _ & Bounds & _).
  specialize (Bounds (base c) ltac:(split; lia)).
  pose proof (proj1 (packet_range n ws)) as Pos. pose proof (buffer_holds n N) as Size.
  refine (resume a outer ge lo post (S site) at_return t rc n ws ks (base c) _ _ _ _ Normal Exceptional).
  - lia.
  - pose proof (placement _ _ _ Loan) as Place. rewrite <- Packet in Place.
    rewrite SP,wrap_add_l,<- Place. apply wrap_small.
    pose proof (ceiling _ _ _ Loan). pose proof (get_reg_range S64 RDI (call_machine c)). unfold base in *. lia.
  - apply (SelectBufferCall.mapped_stack w md outer Ready t _ Back). lia.
  - lia.
Qed.

(** A normal tuple return has already cleared the status. The saved
    projection now applies at the first copy, with the same memory
    and mapping that the child left behind. *)
Theorem ordinary ge lo post at_return t ks T K ro m target out :
  backed outer t -> reply T K ro m c n target t out ->
  SelectSavedReturn.restored md outer parent c l lf rc n ws t ->
  (forall h k, let v := released pop h t in let y := checked k v in
    passes a [test;branch exc] v y -> stack y = base c -> bytes y = bytes t -> mapped y = mapped t ->
    projected md outer parent l lf rc n y ->
    fragment result a outer ge lo post (copies rc n ks) after at_return y) ->
  fragment result a outer ge lo post (suffix rc n ws ks) (S site) at_return t.
Proof.
  intros Back (_ & _ & Zero & _ & _ & SP & _) Restored Next.
  apply (saved ge lo post at_return t ks Back SP).
  - intros h k v _ Base Run. apply (Next h k Run Base).
    + exact (released_bytes pop h t).
    + exact (released_map pop h t).
    + apply project. intro j. exact (proj2 (proj2 (Restored h j))).
  - intros h k v Raised. contradiction.
Qed.
End Saved.
