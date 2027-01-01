(** The snapshot helper can stop on exhaustion. When it returns, the
    new object is the IR snapshot of the packet the caller sent. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics Identity.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Procedure
  Amd64ProcedureLoop Amd64AuditDecode Amd64File Amd64Checks Amd64NativeHeap Located Gimso SelectTerms
  SelectRep SelectFile SelectRuntime SelectRetained SelectGetter SelectHelper SelectRouting SelectHeap
  SelectFootprint SelectGenericSend SelectPromotion SelectVariadicStep.
From Backend Require PacketRoot ImageOrigin ColdOrigin ProviderFrames SelectExternal ProviderCursor.
From Backend Require History SelectReserved SelectBankGrow.
Import ListNotations.
Local Open Scope Z_scope.

(** The snapshot must leave room for all the body's declarations, even
    when the public call has no older frames with local objects. *)
Definition reserved_locals w md c next := local_requirements w md c ->
  local_objects (call_function c) <> [] ->
  SelectLocalSpace.room (local_space w) next (SelectLocalState.cost (call_function c)).

Section Helper.
Context {rt code} (a : addresses rt code) (mode : routing a)
  (continue : nat -> machine -> Prop) (c : function_call).
Let s := call_machine c.
Let physical := ImageOrigin.lender c.
Let line := ins0 "call" [plt helper].
Theorem call w md outside l pc v args K ro arrays :
  let m := lc_mem l in let xs := call_arguments c in let J := small w K v m xs in
  preservation w md c -> (forall x, private (registered_frame w) x -> ~ lent physical x) ->
  0 <= limit s - stack_slack -> Runtime.freed_empty (m_regions (call_memory c)) ->
  lc_mem l = call_memory c -> honest w rt -> compiles_to_amd64 md code ->
  reaches mode c pc v -> nth_error code pc = Some line ->
  site s helper v -> top_link s v = top s -> reg64_at v RDI = tls s ->
  reg64_at v RSI = 8 * Z.of_nat (List.length args) -> (List.length args <= 32)%nat ->
  packet_at c (home_lower w K m ro v) v 0 args xs -> retained_on w md c l v J ro arrays ->
  returns_outside a c -> sites_for_by (fun p u => SelectRouting.needs (code:=code) w p /\ reaches mode c p u /\
    forall x, nth_error code p = Some x -> stays mode x u) outside w md physical a ->
  (forall t (more : tracked) flags arr, let b := reg64_at t RAX in let next := promoted m xs b in
    borrowed_storage w physical helper v t -> thread_call 0 None v t -> reg64_at t RDX = b ->
    forallb snapshot_word xs = true -> (xs <> [] -> fresh m (packet_request xs) b) ->
    (xs <> [] -> b + req_extent (packet_request xs) <= 2^48) -> (xs = [] -> b = 0) ->
    (xs <> [] -> more (new_id m b) /\ flags (new_id m b) = true) -> extends J m ro more next flags ->
    (forall cfg, lc_mem cfg = next -> retained_on w md c cfg t more flags arr) ->
    History.paid w m next -> reserved_locals w md c next -> reaches mode c (S pc) t -> continue (S pc) t) ->
  ProviderCursor.cursor a mode c continue pc v.
Proof.
  intros m xs J Facts Away Low Empty Mem H Built Reach Here Site Head Thread Size Count Packet State Out Sites Next.
  pose proof (proj1 Site) as Range. change (limit s - 1072 <= stack v <= stack s) in Range.
  assert (External : label_pc code helper = None) by (eapply SelectExternal.compiled_external; [exact Built|reflexivity]).
  assert (Local : stays mode line v) by (eapply runtime_here; [exact Here|exact External|reflexivity]).
  assert (SameMachine : call_machine physical = s) by (unfold physical,ImageOrigin.lender; destruct (PacketRoot.adapter c); reflexivity).
  assert (Outside : returns_outside a physical) by (unfold returns_outside; rewrite SameMachine; exact Out).
  assert (Lend : valid_call w helper v /\ borrows w physical helper v).
  { refine (Sites pc line helper v m H Built Outside (conj _ (conj Reach _)) Here _ (history_at _ _ _ _ _ _ _ _ State) _ _ _).
    - exists helper. split; [exact Here|]. split; [unfold helper,reporter; simpl; intuition discriminate|now left].
    - intros x X. rewrite Here in X. now injection X as <-.
    - left. split; [exact External|reflexivity].
    - left. now rewrite SameMachine.
    - rewrite SameMachine. exact (locks_at _ _ _ _ _ _ _ _ State).
    - intros Bad; discriminate. }
  destruct Lend as [Valid Loan].
  assert (Input : checked_input w helper v) by exact Valid.
  eapply ProviderCursor.local; [exact Here|exact Local| |].
  - exists (Basic (Invoke helper)). split.
    + change (match label_pc code helper with Some q => Some (Direct q) | None => Some (Basic (Invoke helper)) end = Some (Basic (Invoke helper))).
      now rewrite External.
    + intros p n r Touch. injection Touch as <- <- <-. left. left.
      pose proof (get_reg_range S64 RSP v) as Bound. fold (stack v) in Bound. fold s in Low |- *.
      change (limit s - stack_slack <= wrap S64 (stack v - 8) /\ wrap S64 (stack v - 8) + 8 <= stack s + 8 /\
        (Write = Write -> wrap S64 (stack v - 8) + 8 <= stack s)).
      unfold stack_slack in Low |- *. rewrite wrap_small by lia. lia.
  - intro h. pose proof (external_plt a h pc helper v External ltac:(discriminate) ltac:(discriminate)) as Step.
    assert (No : reporter_reason helper = None) by reflexivity. rewrite No in Step.
    unfold ins0,helper_result in Step. destruct (call_helper rt helper v) as [t|] eqn:Call.
    2: { assert (Ordinary : ~ reporter helper) by (unfold helper,reporter; simpl; intuition discriminate).
         destruct (total _ _ H helper v Input Ordinary Call) as [why Halt].
         unfold without_return,runtime_stop in Step. rewrite Halt in Step. rewrite Step.
         destruct (stop_ok _ _ H helper v why Input Call Halt) as [->|[_ Large]]; [right; now exists helper,v|].
         unfold max_allocation_size in Large. lia. }
    left. exists (S pc),t. split; [exact Step|]. apply ProviderCursor.handoff.
    assert (At : reaches mode c (S pc) t) by (eapply reach_step; [exact Reach|exact Here|exact Local|exact Step]).
    pose proof (borrowed_ok _ _ H physical helper v t Input Loan Call) as Storage.
    destruct (packet_words _ _ _ _ _ _ _ _ Thread Count Packet) as (Len & Words & Cells).
    destruct (shadows_at _ _ _ _ _ _ _ _ State) as (_ & _ & _ & Auth & _).
    destruct (packet_cut w _ _ _ _ _ Auth Cells) as [Roots Narrow]. rewrite <- Len in Size.
    destruct (promote_packet w J m ro arrays v t xs Size Words Narrow Roots (history_at _ _ _ _ _ _ _ _ State)
      (retained_heap _ _ _ _ _ _ _ _ State) (promote_ok _ _ H _ _ Valid Call))
      as (ThreadCall & Pair & W & Fresh & End & Safe & Hist & array & Kept).
    pose proof (ProviderFrames.retain w md rt c l v t J ro arrays) as Keep.
    assert (Space : forall p n, stable w -> fst (local_space w) <= p ->
      SelectLocalSpace.room (p,snd (local_space w)) m n ->
      SelectLocalSpace.room (p,snd (local_space w)) (promoted m xs (reg64_at t RAX)) n).
    { intros p n Stable Start Room. rewrite <- Mem in Empty.
      exact (SelectBankGrow.promote_room w J m ro arrays v t xs _ _ n Stable Start eq_refl Room Empty Size Words Narrow Roots
        (history_at _ _ _ _ _ _ _ _ State) (retained_heap _ _ _ _ _ _ _ _ State) (promote_ok _ _ H _ _ Valid Call)). }
    assert (Reserved : reserved_locals w md c (promoted m xs (reg64_at t RAX))).
    { intros Laws Has. rewrite (surjective_pairing (local_space w)).
      apply Space; [exact (local_stable _ _ _ Laws (or_introl Has))|lia|].
      rewrite <- surjective_pairing. unfold m. rewrite Mem. exact (local_room _ _ _ Laws Has). }
    assert (Paid : History.paid w m (promoted m xs (reg64_at t RAX))).
    { split.
      - intros d obj F. destruct xs as [|x xs]; [now left|]. unfold promoted.
        rewrite snapshot_values_regions. exact (allocated_persists _ _ _ _ _ F).
      - intros origin ls Rows Bank. refine (SelectReserved.promote_spare _ _ _ _ _ _ Rows Bank Fresh _).
        intros Stable p n Start Room. exact (Space p n Stable Start Room). }
    destruct xs as [|x xs].
    + destruct Kept as [Zero Same]. assert (Ext : extends J m ro J m ro) by (split; auto).
      exact (Next t J ro arrays Storage ThreadCall Pair W Fresh End (fun _ => Zero) ltac:(contradiction) Ext
        (Keep _ _ _ _ Facts Away H State (proj2 Range) Head Valid Loan Call Storage Hist Ext (fun _ _ F => conj F (fun X => X)) Same) Paid Reserved At).
    + set (b := reg64_at t RAX) in *. set (more := grow J (new_id m b)).
      set (flags := fun d => if oid_eqb d (new_id m b) then true else ro d).
      set (arr := fun d => if oid_eqb d (new_id m b) then array else arrays d).
      assert (Ext : extends J m ro more (promoted m (x::xs) b) flags).
      { split; [intros; now left|]. split; [intros; assumption|]. intros d obj Found Protected.
        destruct (spared_region _ _ _ _ _ _ (Safe ltac:(discriminate)) Found Protected) as [At' Diff].
        unfold promoted,flags. rewrite snapshot_values_regions, Diff. auto. }
      refine (Next t more flags arr Storage ThreadCall Pair W Fresh End ltac:(discriminate) _ Ext
        (Keep _ _ _ _ Facts Away H State (proj2 Range) Head Valid Loan Call Storage Hist Ext _ Kept) Paid Reserved At).
      * intro. split; [now right|unfold flags; now rewrite oid_eqb_refl].
      * intros d e F. split.
        -- unfold promoted. rewrite snapshot_values_regions, (lookup_old _ _ _ _ _ F). reflexivity.
        -- intros [Old|Eq]; [exact Old|]. subst d. now rewrite unused_id in F.
Qed.
End Helper.
