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
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(** The epilogue removes the private [[frame]] from the collector's map.
    The saved bytes then justify the adapter's own restore sequence. *)
Lemma leave E w md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c inner pc resume u rc st b j m fuel K ro arr v0 o :
  let s := call_machine c in let t := call_machine inner in let f := call_function c in let lo := layout_of md in
  let l := at_inst f st [] [] b [] j m fuel in let r := fn_ret f in
  let result := ProviderDelivery.result E w ge in
  PacketRoot.Generic.ready w md c -> returns_outside a c -> SelectInv.program_ok md ge -> open_reached E md ge c l ->
  objects_fit (m_regions m) -> Ledger.account w (call_memory c) m ->
  resume_at a c t resume -> borrowed c inner -> line_at a (address_of a resume) = Some resume ->
  (forall res, Abi.adapter_return r = Some res -> forall j,
    (resume <= j < resume + List.length (SelectSnapshotLines.finish (call_label c) res (PacketRoot.drop f)))%nat -> cut j = false) ->
  surviving s t -> (forall p, stack t <= p < stack s+8 -> bytes u p = bytes t p) ->
  retained_on w md c l u K ro arr -> lock_state w (bytes u) (tls s) = released ->
  PacketRoot.backed c u -> mapped_slots w s K m u -> word_at u (tls t) = limit t ->
  frame rc t u -> frame rc t v0 -> exit_area rc t v0 -> mapped v0 = mapped u -> bytes v0 = bytes u ->
  lfinal ge lo l o -> same_exit (Returned (caller_pc s)) o -> SelectFileExit.packet r o ->
  (forall v, private_change s u v -> get_reg S64 RAX v = 0 -> get_reg S64 RDX v = get_reg S64 RDX v0 ->
    get_reg S64 RCX v = get_reg S64 RCX v0 -> exit_registers K ro m (Returned (caller_pc t)) v o /\
    (forall p, o = Ret (WPtr p) -> home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p))) ->
  fragment (fun _ => result c) a inner ge lo (fun dst next v => dst = Some (Resume resume) /\ next = l /\
    run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut rep c false l resume v)
    (rframe_pop rc ++ rsuccess rc Registers) pc l v0.
Proof.
  intros s t f lo l r result Ready Out Program Path Fit Account Return Loan Addr Tail Prior Keep Heap Lock Back
    (Pages & Scan & Aux) Limit Frame Loaded Area Map0 Bytes0 Final Exit Packet Words.
  pose proof Return as (Adapter & Private & Address & _).
  assert (Root : ProviderRoot.root c inner) by exact (conj Adapter (conj Private Loan)).
  destruct Private as (_ & _ & _ & Floor & TLS & Lim & Head & _).
  fold s t in Floor,TLS,Lim.
  pose proof (ProviderRoot.below _ _ Root) as High. fold t s in High.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl0 & rc0 & K0 & ro0 & _ & _ & _ & _ & (_ & Apart & _) & _ & _ & Outer & _).
  change (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) in Apart.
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
  - intros v Map Bytes Clear D C _ SP BP Link Saved. exists l. split; [apply rt_refl|]. split; [reflexivity|]. split; [reflexivity|].
    rewrite Map0 in Map. rewrite Bytes0 in Bytes. fold t in Bytes.
    assert (Change : private_change s u v) by (intros p X;split; [apply Bytes;rewrite TLS;lia|now rewrite Map]).
    pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
    pose proof (private_metadata_by _ _ _ _ _ Preserve Change) as Meta.
    pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Preserve Heap Map Change) as Kept.
    destruct (Words v Change Clear D C) as [Regs Pin].
    refine (ProviderReturn.resume E w md a mode ge cut rep c l resume v inner o K ro arr Ready Out Program Path
      eq_refl eq_refl Final Exit Fit Packet Return Loan _ _ Regs Pin Kept _ _ _ _ _ Account Tail).
    + exact (conj (eq_sym Address) (conj SP (conj BP (conj Saved Link)))).
    + intros p X. fold s t in X. rewrite Bytes by lia. apply Keep;lia.
    + exact (proj1 (RootInstall.links w md c t v Ready (Z.lt_le_incl _ _ High) TLS Top Prior
        (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Kept)) (metadata_at _ _ _ _ _ _ _ _ Kept))).
    + exact (eq_trans (proj2 (entry_stable _ _ _ Preserve _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Lock).
    + unfold PacketRoot.backed. now rewrite Map.
    + fold s. rewrite <- TLS,<- Lim,<- Limit. apply read_at_agree. intros i I. cbn in I. apply Bytes;lia.
    + refine (unlink_map _ _ _ _ _ _ _ Slots _ Meta Map Bytes). unfold top_link at 1. rewrite <- TLS. exact Link.
Qed.
From Backend Require Import SelectInv SelectWindows LocatedTyped LocatedBindings OpenIR Amd64AuditCompiler.

(** The public IR execution determines the type of the return operand. *)
Lemma typed w md ge c l : program_ok md ge -> PacketRoot.Generic.ready w md c -> reached md ge c l ->
  located_operands (layout_of md) l.
Proof.
  intros (V & Plain & Reads & [G Env]) Ready (fuel & init & first & Neg & Start & Reach).
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (M & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ & _ & _ & _ & _ &
      (_ & _ & _ & Ptr & Canon) & _).
  refine (SelectTyped.open_operands md ge _ _ _ _ _ _ V Plain Reads G M Start _ l Reach).
  intros state Run. apply state_operands; [exact V|].
  assert (Initial : state_form md init).
  { refine (bindings_run md ge _ _ _ fuel init V G M Env (PacketRoot.Generic.initial_bytes w md c Ready) Ptr Canon _ init (rt_refl _ _ _)).
    destruct Start as (fr & st & F & _ & Init & _). now exists fr. }
  enough (LocatedMemory.canonical_memory (c_mem state) /\ state_form md state) by tauto.
  assert (Bytes : LocatedMemory.canonical_memory (c_mem init)).
  { destruct Start as (fr & st & _ & _ & -> & _). exact (PacketRoot.Generic.initial_bytes w md c Ready). }
  clear Start. induction Run; [eapply SelectTyped.import_step; eassumption|auto|].
  destruct (IHRun1 Initial Bytes). now apply IHRun2.
Qed.

(** A return outside a call's resume sequence runs in the body's own frame. *)
Lemma active_return w md os rt (a : addresses rt (output_lines os)) inner pc u f st b j m fuel :
  let l := at_inst f st [] [] b [] j m fuel in
  ~ resume_suffix md os pc -> phase w md os a inner l pc u -> active_frame w md os a inner (call_machine inner) l u.
Proof.
  intros l Fresh Phase. inversion Phase; subst.
  - match goal with H : call_frame _ _ = Some _ |- _ => unfold call_frame in H;
      destruct (_ <? _)%nat; [discriminate|]; destruct (fn_blocks _); [discriminate|]; injection H as <- end.
    cbn in *. destruct (variadic_func _); discriminate.
  - match goal with H : exists s, active_frame _ _ _ _ _ s _ _ |- _ => destruct H as [s A] end.
    destruct (suspended_at _ _ _ _ _ _ _ _ A) as (ls & Chain & _). inversion Chain; subst. exact A.
  - contradiction.
Qed.

(** A word result may come from the low half of a long temporary.
    A pointer needs a second home for its lower word. *)
Definition checked x j := match fn_ret (fn x), j with
  | RVoid, JRetVoid => True
  | RClass P, JRet src => SelectFamilies.pointer_source x src = true
  | RClass W, JRet src => SelectFamilies.integer_source x W src = true
  | RClass L, JRet src => SelectFamilies.integer_source x L src = true
  | _, _ => False end.

Definition loads rc r j := match j with JRet src => rret_value rc r src | _ => [] end.

(** The private machine supplies the result word. The public call
    accounts for the memory accesses and the final IR step. *)
Theorem boundary E w md os rt (a : addresses rt (output_lines os)) (mode : routing a) ge rep c inner x st b j m fuel u allow_locals sites
    (test : PacketRoot.adapter c = true) :
  let l := at_inst (fn x) st [] [] b [] j m fuel in let pc := start os x in let rc := context x in
  let result := ProviderDelivery.result E w ge in
  Amd64Compiled.force_pieces (module_code_allocated md) = Some os -> In x (items md) -> fn x = call_function c ->
  checked x j ->
  RootCut.at_root E w md os a ge (o:=c) (RootKind.Adapter inner test) allow_locals sites [] l pc u ->
  open_reached E md ge c l -> Ledger.account w (call_memory c) m ->
  exists resume, cuts os md resume = false /\
    fragment_with BufferEntry.owned result a c ge (layout_of md) (fun dst next v => dst = Some (Resume resume) /\ next = l /\
    run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c false l resume v)
    (loads rc (fn_ret (fn x)) j ++ rframe_pop rc ++ rsuccess rc Registers) pc l u.
Proof.
  intros l pc rc result Pieces X Fn Input State Actual Account.
  destruct State as [Now|[_ (y & first & bs & store & fuel' & base & resume & im & Bad & _)]]; [|discriminate].
  destruct Now as [[Ready _ _] [Out _] _ Program Path Replay Back Anchor _ Phase Roots _ _].
  destruct Phase as [[_ Phase]|[Suffix _]]; [|now elim (SelectFamilies.fresh_cut md os Pieces x X)].
  unfold ImageOrigin.source in Ready. unfold ImageOrigin.backed,ImageOrigin.lent in Back. unfold RootKind.anchor in Anchor.
  rewrite test in Ready,Back,Anchor.
  destruct Anchor as (pl & base & resume & _ & _ & _ & _ & Return & Addr & Tail & Loan & _ & Prior & _ & _ & Keep).
  destruct Roots as (K & ro & arr & Heap & _ & [Demand _] & _ & Slots & Lock).
  pose proof (active_return w md os rt a inner pc u _ st b j m fuel (SelectFamilies.fresh_cut md os Pieces x X) Phase) as A.
  destruct A as [Active _ Area Homes _ _ _ _ Limit _].
  destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
  pose proof (typed w md ge c l Program Ready Path) as Typed.
  pose proof Active as (p & q & P0 & C & Body). change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some p) in P0.
  rewrite Plan in P0. injection P0 as <-. change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some q) in C.
  rewrite Ctx in C. injection C as <-. pose proof (Area _ _ Plan Ctx) as Exit.
  pose proof (proj1 Replay) as Fit. pose proof (body_frame _ _ _ _ _ Body) as Frame.
  unfold l in Actual,Heap. rewrite Fn in Actual,Heap.
  pose proof (fun pc0 v0 o => leave E w md a mode ge (cuts os md) rep c inner pc0 resume u rc st b j m fuel K ro arr v0 o
    Ready Out Program Actual Fit Account Return Loan Addr Tail Prior Keep Heap Lock Back Slots Limit Frame) as Run.
  rewrite <- Fn in Run.
  exists resume. split.
  { pose proof Return as (_ & _ & _ & _ & res & Kind & _). apply (Tail res Kind).
    unfold SelectSnapshotLines.finish. rewrite app_length. cbn [List.length]. lia. }
  refine (RootEntry.transport a c inner ge _ result _ _ _ _ _ _
    (conj test (conj (proj1 (proj2 Return)) Loan)) _ (fun _ _ _ H => H)).
  unfold checked in Input. unfold l in *. destruct (fn_ret (fn x)) as [k| |ks|] eqn:Kind; [destruct k| | |];
    destruct j as [| |src| | |]; try contradiction.
  1: pose (half := true).
  2: pose (half := false).
  1,2:
    destruct (SelectFamilies.integer_at md x (call_machine inner) st [] [] b [] (JRet src) m fuel u half src X Input
      (fun n k d T H => Homes _ _ n k d Plan Ctx T (or_introl (eq_sym H))) ltac:(intros n ->;now left) Active Typed) as (z & Word);
    destruct (return_load a inner (layout_of md) (at_inst (fn x) st [] [] b [] (JRet src) m fuel) rc u _ src z half
      "d"%string RDX (or_introl (conj eq_refl eq_refl)) Word (proj1 Frame)) as (op & suf & args0 & Load & Safe & Step);
    cbn [loads rret_value]; unfold half in Load; cbn -[rload] in Load; rewrite Load; split; [exact Safe|]; intro h; rewrite Step;
    eexists; split; [apply rt_refl|]; left; split; [reflexivity|];
    refine (Run _ (set_reg S64 RDX (wrap (width half) z) u) (Ret (WInt (wrap (width half) z))) _ _ eq_refl eq_refl _ I _ _);
    [destruct Frame as (BP & SP & TP & Rest & Words); split; [exact BP|]; split; [exact SP|]; split; [exact TP|];
     split; [|exact Words]; intros reg CS Miss; specialize (Rest reg CS Miss); destruct reg;exact Rest
    |destruct Exit; constructor;assumption
    |exists st; split; [apply loses_same|];
     change (Semantics.step ge (mkConfig (Semantics.mkFrame (fn x) (view (lo_place (layout_of md) (fn x)) st) [] None
       (Exec b [] (JRet src))) [] m fuel) = Done (Ret (WInt (wrap (width half) z))));
     cbn -[value_x view invalidate_locals]; rewrite Kind; cbn -[value_x view invalidate_locals];
     pose proof (input_value _ _ _ ge _ _ _ half Word) as V; unfold half in V; cbn -[value_x view] in V; now rewrite V
    |apply SelectFileExit.single; split; [apply wrap_range|now split]
    |intros v Change Clear D C0; split; [split; [exact Clear|rewrite D,get_set_reg_same by easy;apply wrap_wider;cbn;lia]|discriminate]].
  - destruct (SelectFamilies.pair_at w md allow_locals false x (call_machine inner) st [] [] b [] (JRet src) m fuel u src X Input Active Typed
      ltac:(intros n ->;now left)) as (z & lw & cap & Pair & Value & Wide & Pin).
    specialize (Pin K ro Demand).
    destruct (pair_loads a inner (layout_of md) rc u (at_inst (fn x) st [] [] b [] (JRet src) m fuel) src z lw Exit (proj1 Frame) Pair)
      as [(op & suf & args0 & Load & Safe & Step) (op' & suf' & args' & Lower & Safe' & Step')].
    cbn [loads rret_value]. rewrite Load,Lower. split; [exact Safe|]. intro h. rewrite Step.
    eexists. split; [apply rt_refl|]. left. split; [reflexivity|]. split; [exact Safe'|]. intro h'. rewrite Step'.
    eexists. split; [apply rt_refl|]. left. split; [reflexivity|].
    refine (Run _ (set_reg S64 RCX lw (set_reg S64 RDX (wrap S64 z) u)) (Ret (WPtr (mkPtr (wrap S64 z) cap))) _ _ eq_refl eq_refl _ I _ _).
    + destruct Frame as (BP & SP & TP & Rest & Words). split; [exact BP|]. split; [exact SP|]. split; [exact TP|].
      split; [|exact Words]. intros reg CS Miss. specialize (Rest reg CS Miss). destruct reg;exact Rest.
    + destruct Exit. constructor;assumption.
    + exists st. split; [apply loses_same|].
      change (Semantics.step ge (mkConfig (Semantics.mkFrame (fn x) (view (lo_place (layout_of md) (fn x)) st) [] None
        (Exec b [] (JRet src))) [] m fuel) = Done (Ret (WPtr (mkPtr (wrap S64 z) cap)))).
      cbn -[value_x view invalidate_locals]. rewrite Kind. cbn -[value_x view invalidate_locals].
      specialize (Value ge). cbn -[value_x view] in Value. now rewrite Value.
    + apply SelectFileExit.single. split; [exact I|split; [apply wrap_range|exact I]].
    + intros v Change Clear D C0.
      pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
      pose proof (home_change w K K m m ro ro u v _ _ Pin eq_refl (fun _ H => conj H eq_refl) (fun _ _ H => H) (fun _ _ _ _ => eq_refl)
        (private_metadata_by _ _ _ _ _ Preserve Change)) as Valid.
      rewrite get_set_reg_other in D by discriminate. rewrite get_set_reg_same in D,C0 by easy. rewrite Wide in C0. rewrite wrap_wrap in D.
      split; [split; [exact Clear|split; [exact D|rewrite C0;exact (proj1 (home_evidence _ _ _ _ _ _ _ Valid))]]|].
      intros p Eq. injection Eq as <-. now rewrite C0.
  - refine (Run _ _ RetVoid Frame Exit eq_refl eq_refl _ I _ _).
    + exists st. split; [apply loses_same|]. reflexivity.
    + intros [|dst kind|tuple] Shape; try discriminate. now exists [].
    + intros v Change Clear D C0. split; [exact Clear|discriminate].
Qed.
