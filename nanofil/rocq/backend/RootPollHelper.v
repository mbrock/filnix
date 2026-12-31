(** A loop checks whether the runtime needs its attention before it
    starts another iteration. If the thread flags are clear, it skips
    the call. Otherwise we show that the loop restores the caller's
    [[origin]] after the helper returns. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64EmitStack Amd64File
  Amd64Poll Amd64Checks Amd64AuditRegisters Amd64AuditTransfer Located LocatedAllocation Gimso SelectTerms SelectRep
  SelectFile SelectDriver SelectRuntime SelectRuntimePoll SelectRetained SelectStack.
From Backend Require SelectExternal.
From Backend Require Import SelectRouting.
From Backend Require Import SelectPoll Amd64AuditCompiler.
From Backend Require BufferEntry.
Import ListNotations.
From Backend Require RootKind RootSaved PacketRoot PacketTransfer ProviderRoot ColdOrigin ImageOrigin.
From Backend Require RootHeld.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma poll_return w md c l K ro arrays rt v t :
  PacketRoot.Generic.ready w md c -> helper_prefix c v ->
  honest w rt -> valid_call w poll_helper v -> borrows w (PacketTransfer.physical c) poll_helper v ->
  call_helper rt poll_helper v = Some t -> retained_on w md c l v K ro arrays ->
  rooted w K v (reg64_at v RSI) (lc_mem l) -> PacketRoot.backed c v ->
  thread_call 0 (Some (top v + 8)) v t /\ retained_on w md c l t K ro arrays /\ PacketRoot.backed c t /\
  (forall x, stack v <= x < stack (call_machine c) + 8 -> limit (call_machine c) <= stack v ->
    top v + 16 <= x -> ~ (tls (call_machine c) <= x < tls (call_machine c) + 24) -> bytes t x = bytes v x).
Proof.
  intros Ready Prefix H Valid Loan Call State Roots Map.
  destruct (poll_ok _ _ H K v t Valid Call) as [Conv Survive].
  destruct (borrowed_ok _ _ H _ poll_helper _ _ Valid Loan Call) as (Maps & Keep & Locks & _ & Saved & _ & _ & Caches).
  pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Heap.
  destruct State as [Hist Lock Apart Private Data Meta Shadows Initial Held Hidden].
  destruct (Survive _ _ _ Hist Roots Heap) as (Next & _ & _ & _ & Rules & Protect & Space & Stable).
  destruct (Locks Lock Apart) as [Lock' Apart'].
  split; [exact Conv|]. split.
  { constructor; try assumption; [now apply (Stable _ Loan)|exact (cache_unchanged _ _ _ _ _ _ Data Caches)|
      exact (Protect _ Loan Meta)|exact (Rules _ Loan Shadows)|eapply keep_metadata; eassumption|].
    eapply RootHeld.helper with (name:=poll_helper); [exact Ready|exact H|exact Valid|exact Loan|exact Call|exact Prefix|eassumption|exact Held|apply (Space _ Loan)|auto|].
    intros lw cap Same Lower. eapply home_change; [exact Lower|reflexivity|auto|auto|auto|exact Same]. }
  split.
  { intros x L. rewrite Maps; [now apply Map|].
    now apply (proj1 (PacketTransfer.physical_loan c x (proj1 (proj2 (PacketRoot.Generic.initial_call _ _ _ Ready))))). }
  intros x Range Bound Hole Outside. apply Keep; [apply lent_stack; cbn [PacketTransfer.physical call_machine]; unfold stack_slack; lia|assumption|].
  change (stack v + 0 <= x /\ (x < top v + 8 \/ top v + 8 + 8 <= x) /\ True). intuition lia.
Qed.
Section Slow.
Context {rt os} (a : addresses rt (output_lines os)) (mode : routing a) (w : world) (md : Syntax.module) (c inner : function_call).
Let code := output_lines os.
Let s := call_machine c.

(** The loop has already moved the values it needs for the next
    iteration. We wait until the helper returns before we read the
    two registers it can overwrite. *)
Theorem slow_poll_by pc l pm rc entry links st K ro arrays v origin :
  let cx := rc_cx rc in let p := top v + 8 in
  RootSaved.setup w md c inner -> honest w rt -> compiles_to_amd64 md code -> returns_outside a c /\ RootKind.support w md os a mode c ->
  reaches mode c pc v -> nth_error code pc = Some (ins0 "call" [plt poll_helper]) ->
  limit s <= stack v <= stack s -> stack v mod 16 = 0 ->
  chain md (call_machine inner) (lc_callers l) entry v links -> protected pm rc entry v ->
  rc_framed rc = true -> top v <> 0 ->
  homes pm rc entry st v -> frame rc entry v ->
  retained_on w md c l v K ro arrays -> rooted w K v (reg64_at v RSI) (lc_mem l) -> PacketRoot.backed c v ->
  effective_address (mkAddress RBP (eight - cx_base cx)) v = p ->
  stack v <= p -> p + 8 <= stack entry -> (stack s + 8 <= tls s \/ tls s + 24 <= stack v) ->
  accessible S64 p s = true ->
  valid_call w poll_helper v /\ borrows w (PacketTransfer.physical c) poll_helper v /\ forall t, call_helper rt poll_helper v = Some t ->
    let u := restore cx t origin in
    effective_address (mkAddress RBP (eight - cx_base cx)) t = p /\
    BufferEntry.owned c (lc_mem l) (set_reg S64 RAX origin t) p 8 Write /\ accessible S64 p t = true /\
    retained_on w md c l u K ro arrays /\ PacketRoot.backed c u /\ chain md (call_machine inner) (lc_callers l) entry u links /\
    homes pm rc entry (after_poll st u) u /\ frame rc entry u.
Proof.
  intros cx p Setup H Comp [Out Sites] Reach Here Range Align Chain Protect Framed NZ Homes Frame State Roots Map Addr Lo Hi Sep Access.
  pose proof (RootSaved.ready _ _ _ _ Setup) as Ready.
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Setup)) as Below.
  destruct (RootSaved.root _ _ _ _ Setup) as (Test & (_ & _ & _ & _ & T & Lim & Top & _) & _).
  fold s in Below,T,Lim,Top.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Bound & _ & TLS).
  assert (Thread : reg64_at v RDI = tls s) by (rewrite <- T,<- TLS; exact (proj1 Protect)).
  assert (Site : SelectRuntime.site s poll_helper v).
  { split; [exact Range|]. split; [exact Align|]. split; [now left|]. right. right. right. right. left. reflexivity. }
  pose proof (SelectExternal.compiled_external _ _ poll_helper Comp eq_refl) as External.
  pose proof (runtime_here mode pc poll_helper v Here External eq_refl) as Local.
  assert (Ordinary : ~ reporter poll_helper) by (unfold reporter; simpl; intuition discriminate).
  pose proof (service_here mode w c pc v _ Reach Here Local
    (ex_intro _ poll_helper (conj Here (conj Ordinary (or_introl eq_refl))))) as Service.
  unfold RootKind.support,ImageOrigin.lender in Sites. rewrite Test in Sites.
  destruct (Sites pc _ poll_helper v _ H Comp Out Service Here (or_introl (conj External eq_refl))
    (history_at _ _ _ _ _ _ _ _ State) (or_introl Site) (locks_at _ _ _ _ _ _ _ _ State) ltac:(intros Bad; discriminate)) as [Valid Loan].
  split; [exact Valid|]. split; [exact Loan|]. intros t Call u.
  assert (Prefix : helper_prefix c v).
  { pose proof (active_prefix inner _ _ _ _ _ _ Chain Frame Framed (eq_trans Thread (eq_sym T)) ltac:(lia) NZ ltac:(unfold p in Hi; lia)) as Pre.
    unfold helper_prefix in Pre |- *. cbv zeta in Pre |- *. fold s.
    assert (Saved : top (call_machine inner) = top s).
    { change (top_link (call_machine inner) (call_machine inner) = top_link s s). unfold top_link. now rewrite T. }
    unfold top_link in Pre |- *. rewrite T,Saved in Pre.
    destruct Pre as (A & B & C & D). split; [lia|]. split; [exact B|]. split; [lia|exact D]. }
  destruct (poll_return _ _ _ _ _ _ _ _ _ _ Ready Prefix H Valid Loan Call State Roots Map) as (Conv & Next & Maps & Keep).
  destruct (restore_call cx v t origin Conv Addr ltac:(rewrite Thread; unfold p in *; lia)) as [Eq Rest].
  split; [exact Eq|]. split; [left; fold s; unfold stack_slack; lia|]. split.
  - unfold accessible in *. rewrite all_mapped_spec in Access |- *.
    intros i R. rewrite Maps; [now apply Access|]. left. unfold PacketRoot.stack_end. rewrite Test. fold s. unfold stack_slack. cbn in R. lia.
  - split.
    + eapply retained_change_by; [exact Preserve|exact Next|reflexivity|].
      intros x Outside. split; [|reflexivity]. unfold u, restore. rewrite Eq. apply write_bytes_outside.
      fold s in Outside. unfold stack_slack in Outside. change (x < p \/ p + 8 <= x). lia.
    + split; [exact Maps|]. split; [|now apply (poll_frame _ _ _ _ v)].
      eapply suspended_bytes; [exact Chain|]. intros x R. unfold u, restore. rewrite Eq.
      transitivity (bytes t x).
      * apply write_bytes_outside. change (x < p \/ p + 8 <= x). lia.
      * apply Keep; fold s; unfold stack_slack; unfold p in *; lia.
Qed.
End Slow.
