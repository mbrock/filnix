(** A runtime [[getter]] publishes a global object and returns its
    address twice. We keep the physical stack loan separate from the
    public path that reaches the call instruction. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Layout EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64GetterLayout Amd64GetterCache Amd64GetterCold
  Amd64Checks Amd64NativeHeap Amd64File Amd64AuditDecode Amd64LoopGuard Amd64AuditTransfer
  Amd64AuditRegisters Amd64Labels Amd64AuditCompiler Amd64Compiled Located Gimso SelectTerms
  SelectRep SelectRuntime SelectRetained SelectFile SelectFragment SelectReturn SelectCall
  SelectDriver SelectStack SelectGetter SelectHelper SelectCold SelectImportedReturn SelectRouting.
From Backend Require PacketRoot PacketTransfer RootKind ImageOrigin ProviderLoan SelectGetterRoots.
From Backend Require RootHelper RootHeld.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Theorem call {E : OpenIR.effect} {result : FileCall.exit_contract} w md {rt os}
    (a : addresses rt (output_lines os)) (mode : routing a) ge rep c l pc u n K ro arrays :
  let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c in
  let d := PacketTransfer.physical c in let s := call_machine c in let name := getter_symbol (name_text n) in
  PacketRoot.Generic.ready w md c -> honest w rt -> compiles_to_amd64 md (output_lines os) ->
  returns_outside a c /\ RootKind.support w md os a mode c -> environment_of md rt ge -> value_only_import md n ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some (ins0 "call" [plt name]) ->
  stays mode (ins0 "call" [plt name]) u -> label_pc (output_lines os) name = None ->
  limit s <= stack u <= stack s -> stack u mod 16 = 0 ->
  retained_on w md c l u K ro arrays -> entry_roots w c l K u ->
  (forall t, SelectGetterRoots.getter_return w md ge d n u l K ro t ->
    run (cuts os md (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros run d s name Ready H Comp [Out Sites] Env Value Reach Here Route External Range Align State Roots Next.
  destruct (PacketRoot.Generic.initial_imported_value _ _ _ Ready n Value) as (g & flag & obj & Row & _).
  pose proof Roots as (Thread & Free & Frame & _ & _ & Prefix & _ & Live).
  assert (Site : data_getter_site w d name u).
  { split; [exact (classified _ _ _ _ Row)|]. split; [exact Range|now split]. }
  assert (Ord : ~ reporter name) by (unfold reporter,name; simpl; intuition discriminate).
  unfold RootKind.support,ImageOrigin.lender in Sites.
  rewrite (proj1 (proj2 (PacketRoot.Generic.initial_call _ _ _ Ready))) in Sites.
  destruct (Sites pc _ name u _ H Comp Out (service_here mode w c pc u _ Reach Here Route
    (ex_intro _ name (conj Here (conj Ord (or_intror (proj1 Site)))))) Here (or_introl (conj External eq_refl))
    (history_at _ _ _ _ _ _ _ _ State) (or_intror Site) (locks_at _ _ _ _ _ _ _ _ State)
    ltac:(intros Bad; discriminate)) as [Valid Loan].
  refine (RootHelper.invoke w md a mode ge _ _ rep c l pc u name Ready H Reach Here Route External ltac:(unfold name; discriminate) Ord _ Valid Loan _ _).
  - fold s. lia.
  - intros why Halt. change (if data_getter w name then why = BeginOverflow \/ why = Exhausted else False) in Halt.
    rewrite (proj1 Site) in Halt. destruct Halt as [->| ->]; left; exact I.
  - intros t _ _ Call Storage _. exists l. split; [apply rt_refl|]. apply Next.
    destruct (external_data_get _ _ H _ _ _ Row _ _ Valid Call) as (Conv & Origin & Survive & Publish & X & Y).
    destruct (Survive K _ _ _ (history_at _ _ _ _ _ _ _ _ State) Live (retained_heap _ _ _ _ _ _ _ _ State))
      as (Hist & _ & _ & _ & _ & _ & _ & Stable).
    assert (May : may_publish w name = true) by (apply orb_true_iff; right; exact (proj1 Site)).
    destruct (RootHeld.publish _ _ _ _ _ _ _ _ _ name _ Ready H Valid Loan Call Prefix State
      May Hist (Stable d Loan (objects_at _ _ _ _ _ _ _ _ State))) as (K' & ro' & arr & More & After).
    exists (payload_base g),(object_cap (global_id (payload_base g)) flag),K',ro',arr.
    unfold imported_data in Row. destruct (existsb _ _) eqn:Listed; [|discriminate].
    pose proof (linked_data _ _ H _ _ _ Row) as Link. rewrite Listed in Link. destruct Link as (Bounds & _ & _ & Address).
    split; [apply (linked_imported_value _ _ _ Env n _ _ Value); exact Address|].
    split.
    + eapply intact_helper; [|exact Thread|now left|right; right; right; now exists n|exact Storage|exact Conv].
      constructor; [intros r _; reflexivity|unfold top; now rewrite Thread|reflexivity|unfold links_kept; auto|intros; reflexivity|intros; reflexivity|intros; now split|unfold rows_kept; repeat split|unfold SelectAuxGetter.arrays_kept; repeat split].
    + split; [apply Origin; change (tls u = tls (call_machine c)) in Thread; change (top_link u u <> 0); unfold top_link; rewrite Thread; exact (proj1 (proj2 Prefix))|]. split.
      * destruct Storage as (_ & _ & _ & Same & _). eapply eq_trans; [apply Same|exact Free]. unfold name; simpl; intuition discriminate.
      * split; [exact X|]. split; [exact Y|]. split; [exact More|]. split; [now apply ProviderLoan.retained|].
        assert (Lock : lock_state w (bytes u) (tls u) = released) by (change (tls u) with (reg64_at u RDI); now rewrite Thread).
        destruct (Publish Lock) as (_ & _ & Left & Right).
        destruct (data_at _ _ _ _ _ _ _ _ After _ _ _ Row) as (_ & _ & Pair).
        destruct (Pair ltac:(lia) ltac:(lia)) as (_ & _ & Kept & RO & region & Found & _).
        left. left. rewrite <- RO. split; [exact (RegionRoot _ _ _ _ Found)|right; eauto].
Qed.
