(** The adapter must recover the public return address and the caller's
    saved registers before it delivers a result. A pointer result also
    needs its [[lower]] word to survive the removal of the private frame. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome Amd64Procedure Amd64File
  Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated SelectRep SelectTerms SelectStack SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectMap SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety
  SelectFile SelectRouting PacketBodyCut SelectMapLocal SelectMapOuter SelectMapStack SelectFragment SelectCopy SelectMoves Amd64Flow.
From Backend Require SelectInv SelectFileExit PacketRoot Ledger ProviderDelivery ProviderRoot ProviderReturn ColdOrigin
  SelectSnapshotLines SelectCall SelectAuxRow BufferEntry RootInstall RootEntry RootCut RootKind SelectTyped SelectFamilies.
From Backend Require Import SelectInv SelectWindows LocatedTyped LocatedBindings OpenIR Amd64AuditCompiler SelectLiveness SelectTrack RootReturn.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(** The epilogue removes the private [[frame]] from the collector's map.
    The saved bytes then justify the adapter's own restore sequence. *)
Lemma leave_from E result w md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c inner pc resume u rc st ls b j m fuel K ro arr v0 o first :
  let s := call_machine c in let t := call_machine inner in let f := call_function c in let lo := layout_of md in
  let l := at_inst f st ls [] b [] j m fuel in let r := fn_ret f in
  preservation w md c -> (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) ->
  resume_at a c t resume -> borrowed c inner -> line_at a (address_of a resume) = Some resume ->
  surviving s t -> (forall p, stack t <= p < stack s+8 -> bytes u p = bytes t p) ->
  retained_on w md c l u K ro arr -> lock_state w (bytes u) (tls s) = released ->
  PacketRoot.backed c u -> mapped_slots w s K m u -> word_at u (tls t) = limit t ->
  frame rc t u -> frame rc t v0 -> exit_area rc t v0 -> mapped v0 = mapped u -> bytes v0 = bytes u ->
  lfinal ge lo l o -> same_exit (Returned (caller_pc s)) o -> SelectFileExit.packet r o ->
  (forall v, private_change s u v -> get_reg S64 RAX v = 0 -> get_reg S64 RDX v = get_reg S64 RDX v0 ->
    get_reg S64 RCX v = get_reg S64 RCX v0 -> exit_registers K ro m (Returned (caller_pc t)) v o /\
    (forall p, o = Ret (WPtr p) -> home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p))) ->
  lreachable ge lo first l ->
  (forall v, lfinal ge lo l o -> same_exit (Returned (caller_pc s)) o -> SelectFileExit.packet r o ->
    SelectFramed.restored inner (address_of a resume) v ->
    (forall x, stack t + 8 <= x < stack s + 8 -> bytes v x = bytes t x) ->
    exit_registers K ro m (Returned (caller_pc t)) v o ->
    (forall p, o = Ret (WPtr p) -> home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p)) ->
    retained_on w md c l v K ro arr -> callers_linked w s s v -> lock_state w (bytes v) (tls s) = released ->
    PacketRoot.backed c v -> word_at v (tls s) = limit s -> mapped_slots w s K m v ->
    run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut rep c false l resume v) ->
  fragment (fun _ => result c) a inner ge lo (fun dst next v => dst = Some (Resume resume) /\ next = l /\
    run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut rep c false l resume v)
    (rframe_pop rc ++ rsuccess rc Registers) pc first v0.
Proof.
  intros s t f lo l r Preserve Apart Return Loan Addr Prior Keep Heap Lock Back
    (Pages & Scan & Aux) Limit Frame Loaded Area Map0 Bytes0 Final Exit Packet Words Prefix Finish.
  pose proof Return as (Adapter & Private & Address & _).
  assert (Root : ProviderRoot.root c inner) by exact (conj Adapter (conj Private Loan)).
  destruct Private as (_ & _ & _ & Floor & TLS & Lim & Head & _).
  fold s t in Floor,TLS,Lim.
  pose proof (ProviderRoot.below _ _ Root) as High. fold t s in High.
  destruct (entry_frames _ _ _ Preserve) as [K0 Outer].
  assert (Top : top_link t t = top s) by (unfold top_link at 1;rewrite TLS;exact Head).
  assert (NZ : rc_framed rc = true -> frame_link rc t <> 0).
  { intro H. pose proof (proj1 (exit_link _ _ _ Area H)). pose proof (exit_low _ _ _ Area). unfold frame_link,at_slot. lia. }
  assert (Slots : return_map w K m s t u).
  { split; [exact Pages|]. split; [exact TLS|]. split; [split|].
    - rewrite Top,TLS. apply (lower_floor _ _ _ (stack s+8)); [lia|].
      exact (proj1 (outer_shape _ _ _ (proj1 (proj1 (proj1 (import_map _ _ _ _) Outer)))
        (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap)) Pages (metadata_at _ _ _ _ _ _ _ _ Heap))).
    - exact (proj2 (proj1 (frame_words w K m s t u u rc TLS Frame eq_refl NZ) Scan)).
    - exact (proj2 (proj1 (SelectAuxRow.frame_arrays w K m s t u u rc TLS Frame eq_refl NZ) Aux)). }
  eapply SelectCall.numeric_exit with (resume:=resume); [exact Loaded|exact Area| |].
  - change (line_at a (caller_pc t) = Some resume). now rewrite Address.
  - intros v Map Bytes Clear D C _ SP BP Link Saved. exists l. split; [exact Prefix|]. split; [reflexivity|]. split; [reflexivity|].
    rewrite Map0 in Map. rewrite Bytes0 in Bytes. fold t in Bytes.
    assert (Change : private_change s u v) by (intros p X;split; [apply Bytes;rewrite TLS;lia|now rewrite Map]).
    pose proof (private_metadata_by _ _ _ _ _ Preserve Change) as Meta.
    pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Preserve Heap Map Change) as Kept.
    destruct (Words v Change Clear D C) as [Regs Pin].
    refine (Finish v Final Exit Packet _ _ Regs Pin Kept _ _ _ _ _).
    + exact (conj (eq_sym Address) (conj SP (conj BP (conj Saved Link)))).
    + intros p X. fold s t in X. rewrite Bytes by lia. apply Keep;lia.
    + exact (proj1 (RootInstall.links_from w c K0 t v Outer (Z.lt_le_incl _ _ High) TLS Top Prior
        (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Kept)) (metadata_at _ _ _ _ _ _ _ _ Kept))).
    + exact (eq_trans (proj2 (entry_stable _ _ _ Preserve _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Lock).
    + unfold PacketRoot.backed. now rewrite Map.
    + fold s. rewrite <- TLS,<- Lim,<- Limit. apply read_at_agree. intros i I. cbn in I. apply Bytes;lia.
    + refine (unlink_map _ _ _ _ _ _ _ Slots _ Meta Map Bytes). unfold top_link at 1. rewrite <- TLS. exact Link.
Qed.
(** A return outside a call's resume sequence runs in the body's own frame. *)
Lemma active_return_from w md os rt (a : addresses rt (output_lines os)) inner pc u f st ls b j m fuel xs :
  let l := at_inst f st ls [] b xs j m fuel in
  ~ resume_suffix md os pc -> phase w md os a inner l pc u -> active_frame w md os a inner (call_machine inner) l u.
Proof.
  intros l Fresh Phase. inversion Phase; subst.
  - match goal with H : call_frame _ _ = Some _ |- _ => unfold call_frame in H;
      destruct (_ <? _)%nat; [discriminate|]; destruct (fn_blocks _); [discriminate|]; injection H as <- end.
    cbn in *. destruct (variadic_func _); discriminate.
  - match goal with H : exists s, active_frame _ _ _ _ _ s _ _ |- _ => destruct H as [s A] end.
    destruct (suspended_at _ _ _ _ _ _ _ _ A) as (links & Chain & _). inversion Chain; subst. exact A.
  - contradiction.
Qed.

(** The private body loads the same registers for either kind of
    packet. The continuation decides how to deliver the result after
    the processor has removed the frame. *)
Lemma loads_by w md os rt (a : addresses rt (output_lines os)) ge c inner x st ls b j m fuel u xs K ro result post after :
  let l := at_inst (fn x) st ls [] b [] j m fuel in let rc := context x in
  let first := at_inst (fn x) st ls [] b xs j m fuel in let t := call_machine inner in
  invalidate_locals ls m = Some after ->
  In x (items md) -> checked x j -> preservation w md c -> located_operands (layout_of md) l ->
  active_frame w md os a inner t first u -> demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
  (forall pc v0 o, frame rc t u -> frame rc t v0 -> exit_area rc t v0 -> mapped v0 = mapped u -> bytes v0 = bytes u ->
    lfinal ge (layout_of md) l o -> same_exit (Returned (caller_pc (call_machine c))) o -> SelectFileExit.packet (fn_ret (fn x)) o ->
    (forall v, private_change (call_machine c) u v -> get_reg S64 RAX v = 0 -> get_reg S64 RDX v = get_reg S64 RDX v0 ->
      get_reg S64 RCX v = get_reg S64 RCX v0 -> exit_registers K ro m (Returned (caller_pc t)) v o /\
      (forall p, o = Ret (WPtr p) -> home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p))) ->
    fragment result a inner ge (layout_of md) post (rframe_pop rc ++ rsuccess rc Registers) pc first v0) ->
  fragment result a inner ge (layout_of md) post
    (loads rc (fn_ret (fn x)) j ++ rframe_pop rc ++ rsuccess rc Registers) (start os x) first u.
Proof.
  intros l rc first t Pop X Input Preserve Typed [Active _ Area Homes _ _ _ _ _ _] Demand Run.
  destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
  pose proof Active as (p & q & P0 & C & Body). change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some p) in P0.
  rewrite Plan in P0. injection P0 as <-. change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some q) in C.
  rewrite Ctx in C. injection C as <-. pose proof (Area _ _ Plan Ctx) as Exit.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  unfold checked in Input. unfold l in *. destruct (fn_ret (fn x)) as [k| |ks|] eqn:Kind; [destruct k| | |];
    destruct j as [| |src| | |]; try contradiction.
  1: pose (half := true).
  2: pose (half := false).
  1,2:
    destruct (SelectFamilies.integer_at md x (call_machine inner) st ls [] b [] (JRet src) m fuel u half src X Input
      (fun n k d T H => Homes _ _ n k d Plan Ctx T (or_introl (eq_sym H))) ltac:(intros n ->;now left) Active Typed) as (z & Word);
    destruct (return_load a inner (layout_of md) first rc u _ src z half
      "d"%string RDX (or_introl (conj eq_refl eq_refl)) Word (proj1 Frame)) as (op & suf & args0 & Load & Safe & Step);
    cbn [loads rret_value]; unfold half in Load; cbn -[rload] in Load; rewrite Load; split; [exact Safe|]; intro h; rewrite Step;
    eexists; split; [apply rt_refl|]; left; split; [reflexivity|];
    refine (Run _ (set_reg S64 RDX (wrap (width half) z) u) (Ret (WInt (wrap (width half) z))) Frame _ _ eq_refl eq_refl _ I _ _);
    [destruct Frame as (BP & SP & TP & Rest & Words); split; [exact BP|]; split; [exact SP|]; split; [exact TP|];
     split; [|exact Words]; intros reg CS Miss; specialize (Rest reg CS Miss); destruct reg;exact Rest
    |destruct Exit; constructor;assumption
    |exists st; split; [apply loses_same|];
     change (Semantics.step ge (mkConfig (Semantics.mkFrame (fn x) (view (lo_place (layout_of md) (fn x)) st) ls None
       (Exec b [] (JRet src))) [] m fuel) = Done (Ret (WInt (wrap (width half) z))));
     cbn -[value_x view invalidate_locals]; rewrite Kind; cbn -[value_x view invalidate_locals];
     pose proof (input_value _ _ _ ge _ _ _ half Word) as V; unfold half in V; cbn -[value_x view] in V;
     rewrite V; cbn -[invalidate_locals]; unfold return_step; cbn [fr_locals c_frame c_mem]; now rewrite Pop
    |apply SelectFileExit.single; split; [apply wrap_range|now split]
    |intros v Change Clear D C0; split; [split; [exact Clear|rewrite D,get_set_reg_same by easy;apply wrap_wider;cbn;lia]|discriminate]].
  - destruct (SelectFamilies.pair_at w md true false x (call_machine inner) st ls [] b [] (JRet src) m fuel u src X Input Active Typed
      ltac:(intros n ->;now left)) as (z & lw & cap & Pair & Value & Wide & Pin).
    specialize (Pin K ro Demand).
    destruct (pair_loads a inner (layout_of md) rc u first src z lw Exit (proj1 Frame) Pair)
      as [(op & suf & args0 & Load & Safe & Step) (op' & suf' & args' & Lower & Safe' & Step')].
    cbn [loads rret_value]. rewrite Load,Lower. split; [exact Safe|]. intro h. rewrite Step.
    eexists. split; [apply rt_refl|]. left. split; [reflexivity|]. split; [exact Safe'|]. intro h'. rewrite Step'.
    eexists. split; [apply rt_refl|]. left. split; [reflexivity|].
    refine (Run _ (set_reg S64 RCX lw (set_reg S64 RDX (wrap S64 z) u)) (Ret (WPtr (mkPtr (wrap S64 z) cap))) Frame _ _ eq_refl eq_refl _ I _ _).
    + destruct Frame as (BP & SP & TP & Rest & Words). split; [exact BP|]. split; [exact SP|]. split; [exact TP|].
      split; [|exact Words]. intros reg CS Miss. specialize (Rest reg CS Miss). destruct reg;exact Rest.
    + destruct Exit. constructor;assumption.
    + exists st. split; [apply loses_same|].
      change (Semantics.step ge (mkConfig (Semantics.mkFrame (fn x) (view (lo_place (layout_of md) (fn x)) st) ls None
        (Exec b [] (JRet src))) [] m fuel) = Done (Ret (WPtr (mkPtr (wrap S64 z) cap)))).
      cbn -[value_x view invalidate_locals]. rewrite Kind. cbn -[value_x view invalidate_locals].
      specialize (Value ge). cbn -[value_x view] in Value. rewrite Value.
      cbn -[invalidate_locals]. unfold return_step. cbn [fr_locals c_frame c_mem]. now rewrite Pop.
    + apply SelectFileExit.single. split; [exact I|split; [apply wrap_range|exact I]].
    + intros v Change Clear D C0.
      pose proof (home_change w K K m m ro ro u v _ _ Pin eq_refl (fun _ H => conj H eq_refl) (fun _ _ H => H) (fun _ _ _ _ => eq_refl)
        (private_metadata_by _ _ _ _ _ Preserve Change)) as Valid.
      rewrite get_set_reg_other in D by discriminate. rewrite get_set_reg_same in D,C0 by easy. rewrite Wide in C0. rewrite wrap_wrap in D.
      split; [split; [exact Clear|split; [exact D|rewrite C0;exact (proj1 (home_evidence _ _ _ _ _ _ _ Valid))]]|].
      intros p Eq. injection Eq as <-. now rewrite C0.
  - refine (Run _ _ RetVoid Frame Frame Exit eq_refl eq_refl _ I _ _).
    + exists st. split; [apply loses_same|].
      change (return_step (mkConfig (Semantics.mkFrame (fn x) (view (lo_place (layout_of md) (fn x)) st) ls None
        (Exec b [] JRetVoid)) [] m fuel) RetVoid = Done RetVoid).
      unfold return_step. cbn [fr_locals c_frame c_mem]. now rewrite Pop.
    + intros [|dst kind|tuple] Shape; try discriminate. now exists [].
    + intros v Change Clear D C0. split; [exact Clear|discriminate].
Qed.
(** The private machine supplies the result word. The public call
    accounts for the memory accesses and the final IR step. *)
Theorem boundary_from E w md os rt (a : addresses rt (output_lines os)) (mode : routing a) ge rep c inner x st b j m fuel u allow_locals sites xs
    (test : PacketRoot.adapter c = true) :
  let l := at_inst (fn x) st [] [] b [] j m fuel in let pc := start os x in let rc := context x in
  let result := ProviderDelivery.result E w ge in
  Amd64Compiled.force_pieces (module_code_allocated md) = Some os -> In x (items md) -> fn x = call_function c ->
  checked x j ->
  let first := at_inst (fn x) st [] [] b xs j m fuel in
  local_path ge (layout_of md) [] first l ->
  RootCut.at_root E w md os a ge (o:=c) (RootKind.Adapter inner test) allow_locals sites [] first pc u ->
  open_reached E md ge c first -> Ledger.account w (call_memory c) m ->
  exists resume, cuts os md resume = false /\
    fragment_with BufferEntry.owned result a c ge (layout_of md) (fun dst next v => dst = Some (Resume resume) /\ next = l /\
    run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c false l resume v)
    (loads rc (fn_ret (fn x)) j ++ rframe_pop rc ++ rsuccess rc Registers) pc first u.
Proof.
  intros l pc rc result Pieces X Fn Input first Prefix State PriorPath Account.
  destruct State as [Now|[_ (y & head & bs & store & fuel' & base & resume & im & Bad & _)]]; [|discriminate].
  destruct Now as [[Ready _ _] [Out _] _ Program Path Replay Back Anchor _ Phase Roots _ _].
  destruct Phase as [[_ Phase]|[Suffix _]]; [|now elim (SelectFamilies.fresh_cut md os Pieces x X)].
  unfold ImageOrigin.source in Ready. unfold ImageOrigin.backed,ImageOrigin.lent in Back. unfold RootKind.anchor in Anchor.
  rewrite test in Ready,Back,Anchor.
  destruct Anchor as (pl & base & resume & _ & _ & _ & _ & Return & Addr & Tail & Loan & _ & Prior & _ & _ & Keep).
  destruct Roots as (K & ro & arr & Heap & _ & [Demand _] & _ & Slots & Lock).
  pose proof (active_return_from w md os rt a inner pc u _ st [] b j m fuel xs (SelectFamilies.fresh_cut md os Pieces x X) Phase) as A.
  pose proof A as [_ _ _ _ _ _ _ _ Limit _].
  pose proof (proj1 (PacketRoot.Generic.initial_call _ _ _ Ready)) as Member.
  pose proof Program as (Validated & Plain & Reads & Env).
  destruct (carry_path_member _ _ _ _ _ _ Validated Plain Reads Env Member Path Prefix) as (Last & _ & Live).
  pose proof (typed w md ge c l Program Ready Last) as Typed.
  pose proof (local_run _ _ _ _ _ Prefix) as Skip.
  pose proof (extend_run _ _ _ _ _ _ PriorPath (OpenLocated.lift_run _ _ _ _ _ Skip)) as Actual.
  pose proof (proj1 Replay) as Fit.
  assert (LastHeap : retained_on w md c l u K ro arr) by (destruct Heap;constructor;assumption).
  unfold l in Actual,LastHeap. rewrite Fn in Actual,LastHeap.
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl0 & rc0 & K0 & ro0 & _ & _ & _ & _ & (_ & Apart & _) & _).
  pose proof (fun pc0 v0 o => leave_from E result w md a mode ge (cuts os md) rep c inner pc0 resume u rc st [] b j m fuel K ro arr v0 o first
    Preserve Apart Return Loan Addr Prior Keep LastHeap Lock Back Slots Limit) as Run.
  rewrite <- Fn in Run.
  exists resume. split.
  { pose proof Return as (_ & _ & _ & _ & res & Kind & _). apply (Tail res Kind).
    unfold SelectSnapshotLines.finish. rewrite length_app. cbn [List.length]. lia. }
  refine (RootEntry.transport a c inner ge _ result _ _ _ _ _ _
    (conj test (conj (proj1 (proj2 Return)) Loan)) _ (fun _ _ _ H => H)).
  refine (loads_by w md os rt a ge c inner x st [] b j m fuel u xs K ro _ _ m eq_refl X Input Preserve Typed A _ _).
  - intros n ptr Class Need Free Read z0 Slot.
    exact (Demand n ptr Class (proj1 (Live n Need Class Free z0 Slot)) Free Read z0 Slot).
  - intros p v o F G H M B L S P W. refine (Run p v o F G H M B L S P W Skip _).
    intros z Final Exit Packet Rest Same Regs Pin Kept Links Free Mapped End Pages.
    unfold l in *. rewrite Fn in Final,Packet,Kept |- *.
    exact (ProviderReturn.resume E w md a mode ge (cuts os md) rep c _ resume z inner o K ro arr Ready Out Program Actual
      eq_refl eq_refl Final Exit Fit Packet Return Loan Rest Same Regs Pin Kept Links Free Mapped End Pages Account Tail).
Qed.
