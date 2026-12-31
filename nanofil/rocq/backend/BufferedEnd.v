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
Definition checked x j := match fn_ret (fn x), j with
  | RClass Double, JRet src => SelectFamilies.word_input x Double src = true
  | RVoid, JRetVoid => True
  | RClass P, JRet src => SelectFamilies.pointer_source x src = true
  | RClass W, JRet src => SelectFamilies.integer_source x W src = true
  | RClass L, JRet src => SelectFamilies.integer_source x L src = true
  | _, _ => False end.
From Backend Require BufferedLeave BufferedPop BufferedBase BufferedLet BufferedEndLocals FixedActivation FixedAnchor BufferedFrame.
From Backend Require BufferedOrigin SelectGenericLines.
From Backend Require Import Amd64Step Amd64Asm Amd64Xmm Amd64AuditDecode.
Lemma active_return_from w md os rt (a : addresses rt (output_lines os)) inner pc u f st locals b j m fuel xs :
  let l := at_inst f st locals [] b xs j m fuel in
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

(** The private machine supplies the result word. The public call
    accounts for the memory accesses and the final IR step. *)
Theorem boundary_from E w md os rt (a : addresses rt (output_lines os)) (mode : routing a) ge rep c inner x st locals b j m fuel u how sites xs
    (test : BufferedOrigin.fixed_buffer c = true) :
  let l := at_inst (fn x) st locals [] b [] j m fuel in let pc := start os x in let rc := context x in
  let result := BufferedBase.result E w ge in
  Amd64Compiled.force_pieces (module_code_allocated md) = Some os -> In x (items md) -> fn x = call_function c ->
  checked x j ->
  let first := at_inst (fn x) st locals [] b xs j m fuel in
  local_path ge (layout_of md) [] first l ->
  BufferedBase.current w md os a how ge sites [] c inner first pc u ->
  open_reached E md ge c first -> Ledger.account w (call_memory c) m ->
  exists resume, cuts os md resume = false /\
    fragment_with BufferEntry.owned result a c ge (layout_of md) (fun dst next v => dst = Some (Resume resume) /\ next = l /\
    run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c false l resume v)
    (loads rc (fn_ret (fn x)) j ++ rframe_pop rc ++ rsuccess rc Registers) pc first u.
Proof.
  intros l pc rc result Pieces X Fn Input first Prefix State PriorPath Account.
  pose proof State as [Facts [Out _] _ Program Path Replay Back Anchor Control Phase Roots LiveState _].
  destruct Phase as [[_ Phase]|[Suffix _]]; [|now elim (SelectFamilies.fresh_cut md os Pieces x X)].
  assert (Test : BufferedOrigin.buffered c = true /\ PacketRoot.adapter c = false).
  { unfold BufferedOrigin.fixed_buffer in test. apply Bool.andb_true_iff in test as [T N]. apply Bool.negb_true_iff in N. unfold BufferedOrigin.buffered. rewrite N,T. easy. }
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ (proj1 Test) Facts Anchor) as Setup.
  destruct Setup as [Ready Root _ Prior _ _].
  unfold BufferedBase.anchor,BufferedFrame.anchor in Anchor. rewrite (proj2 Test) in Anchor.
  destruct (BufferedPop.position w md os rt a how c inner u Anchor) as [resume Return].
  destruct Anchor as (_ & _ & _ & _ & _ & _ & _ & Keep).
  destruct Roots as (K & ro & arr & Heap & [Excl _] & [Demand _] & _ & Slots & Lock).
  destruct (Control eq_refl) as (_ & Locals & _).
  pose proof (active_return_from w md os rt a inner pc u _ st locals b j m fuel xs (SelectFamilies.fresh_cut md os Pieces x X) Phase) as A.
  destruct A as [Active _ Area Homes _ _ _ _ Limit _].
  destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
  pose proof (BufferedBase.member _ _ _ Ready) as Member.
  pose proof Program as (Validated & Plain & Reads & Env).
  destruct (carry_path_member _ _ _ _ _ _ Validated Plain Reads Env Member Path Prefix) as (Last & _ & Live).
  pose proof (BufferedLet.typed w md ge c l how Program Facts Last) as Typed.
  pose proof (local_run _ _ _ _ _ Prefix) as Skip.
  pose proof (extend_run _ _ _ _ _ _ PriorPath (OpenLocated.lift_run _ _ _ _ _ Skip)) as Actual.
  pose proof Active as (p & q & P0 & C & Body). change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some p) in P0.
  rewrite Plan in P0. injection P0 as <-. change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some q) in C.
  rewrite Ctx in C. injection C as <-. pose proof (Area _ _ Plan Ctx) as Exit.
  pose proof (proj1 Replay) as Fit. pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (LastHeap : retained_on w md c l u K ro arr) by (destruct Heap;constructor;assumption).
  unfold l in Actual,LastHeap. rewrite Fn in Actual,LastHeap.
  destruct (BufferedEndLocals.end_locals w md ge c (fn x) st locals [] b xs j m fuel u _ _ K Program Ready Path Plan Ctx Locals LiveState Excl) as [[Away _] Release].
  destruct (Release u (history_at _ _ _ _ _ _ _ _ LastHeap)) as (post & Pop & _).
  pose proof (fun pc0 v0 o => BufferedLeave.leave_from E w md a mode ge (cuts os md) rep c inner pc0 resume u rc st locals b j m fuel K ro arr v0 o first
    Ready test Out Program Actual Fit Account Return Root Away Release Prior Keep LastHeap Lock Back Slots Limit Frame) as Run.
  rewrite <- Fn in Run. exists resume. split.
  { destruct Return as (_ & _ & _ & _ & _ & _ & _ & _ & _ & res & Kind & _ & Tail). apply Tail.
    unfold SelectGenericLines.epilogue. rewrite length_app. cbn [List.length]. lia. }
  refine (BufferedLeave.transport a c inner ge _ result _ _ _ _ _ _ Root _ (fun _ _ _ H => H)).
  unfold checked in Input. unfold l in *. destruct (fn_ret (fn x)) as [k| |ks|] eqn:Kind; [destruct k| | |];
    destruct j as [| |src| | |]; try contradiction.
  1: pose (half := true).
  2: pose (half := false).
  1,2:
    destruct (SelectFamilies.integer_at md x (call_machine inner) st locals [] b [] (JRet src) m fuel u half src X Input
      (fun n k d T H => Homes _ _ n k d Plan Ctx T (or_introl (eq_sym H))) ltac:(intros n ->;now left) Active Typed) as (z & Word);
    destruct (return_load a inner (layout_of md) first rc u _ src z half
      "d"%string RDX (or_introl (conj eq_refl eq_refl)) Word (proj1 Frame)) as (op & suf & args0 & Load & Safe & Step);
    cbn [loads rret_value]; unfold half in Load; cbn -[rload] in Load; rewrite Load; split; [exact Safe|]; intro h; rewrite Step;
    eexists; split; [apply rt_refl|]; left; split; [reflexivity|];
    refine (Run _ (set_reg S64 RDX (wrap (width half) z) u) (Ret (WInt (wrap (width half) z))) _ _ eq_refl eq_refl _ I _ _ Skip);
    [destruct Frame as (BP & SP & TP & Rest & Words); split; [exact BP|]; split; [exact SP|]; split; [exact TP|];
     split; [|exact Words]; intros reg CS Miss; specialize (Rest reg CS Miss); destruct reg;exact Rest
    |destruct Exit; constructor;assumption
    |exists st; split; [apply loses_same|];
     change (Semantics.step ge (mkConfig (Semantics.mkFrame (fn x) (view (lo_place (layout_of md) (fn x)) st) locals None
       (Exec b [] (JRet src))) [] m fuel) = Done (Ret (WInt (wrap (width half) z))));
     cbn -[value_x view invalidate_locals]; rewrite Kind; cbn -[value_x view invalidate_locals];
     pose proof (input_value _ _ _ ge _ _ _ half Word) as V; unfold half in V; cbn -[value_x view] in V; rewrite V; cbn -[invalidate_locals]; unfold return_step; cbn [fr_locals c_frame c_mem]; now rewrite Pop
    |apply SelectFileExit.single; split; [apply wrap_range|now split]
    |intros v Change Clear D C0 XM; unfold half; split; [split; [exact Clear|cbn [SelectAdapterExit.staged SelectAdapterExit.double_result];rewrite D,get_set_reg_same by easy;apply wrap_wider;cbn;lia]|discriminate]].
  - destruct (SelectFamilies.pair_at w md true true x (call_machine inner) st locals [] b [] (JRet src) m fuel u src X Input Active Typed
      ltac:(intros n ->;now left)) as (z & lw & cap & Pair & Value & Wide & Pin).
    specialize (Pin K ro ltac:(intros n ptr Class Need Free Read z0 Slot;
      exact (Demand n ptr Class (proj1 (Live n Need Class Free z0 Slot)) Free Read z0 Slot))).
    destruct (pair_loads a inner (layout_of md) rc u first src z lw Exit (proj1 Frame) Pair)
      as [(op & suf & args0 & Load & Safe & Step) (op' & suf' & args' & Lower & Safe' & Step')].
    cbn [loads rret_value]. rewrite Load,Lower. split; [exact Safe|]. intro h. rewrite Step.
    eexists. split; [apply rt_refl|]. left. split; [reflexivity|]. split; [exact Safe'|]. intro h'. rewrite Step'.
    eexists. split; [apply rt_refl|]. left. split; [reflexivity|].
    refine (Run _ (set_reg S64 RCX lw (set_reg S64 RDX (wrap S64 z) u)) (Ret (WPtr (mkPtr (wrap S64 z) cap))) _ _ eq_refl eq_refl _ I _ _ Skip).
    + destruct Frame as (BP & SP & TP & Rest & Words). split; [exact BP|]. split; [exact SP|]. split; [exact TP|].
      split; [|exact Words]. intros reg CS Miss. specialize (Rest reg CS Miss). destruct reg;exact Rest.
    + destruct Exit. constructor;assumption.
    + exists st. split; [apply loses_same|].
      change (Semantics.step ge (mkConfig (Semantics.mkFrame (fn x) (view (lo_place (layout_of md) (fn x)) st) locals None
        (Exec b [] (JRet src))) [] m fuel) = Done (Ret (WPtr (mkPtr (wrap S64 z) cap)))).
      cbn -[value_x view invalidate_locals]. rewrite Kind. cbn -[value_x view invalidate_locals].
      specialize (Value ge). cbn -[value_x view] in Value. rewrite Value; cbn -[invalidate_locals]; unfold return_step; cbn [fr_locals c_frame c_mem]; now rewrite Pop.
    + apply SelectFileExit.single. split; [exact I|split; [apply wrap_range|exact I]].
    + intros v Change Clear D C0 XM.
      pose proof (BufferedBase.preserve _ _ _ Ready) as Preserve.
      pose proof (home_change w K K m m ro ro u v _ _ Pin eq_refl (fun _ H => conj H eq_refl) (fun _ _ H => H) (fun _ _ _ _ => eq_refl)
        (private_metadata_by _ _ _ _ _ Preserve Change)) as Valid.
      rewrite get_set_reg_other in D by discriminate. rewrite get_set_reg_same in D,C0 by easy. rewrite Wide in C0. rewrite wrap_wrap in D.
      split; [split; [exact Clear|split; [exact D|cbn [SelectAdapterExit.staged SelectAdapterExit.double_result];rewrite C0;exact (proj1 (home_evidence _ _ _ _ _ _ _ Valid))]]|].
      intros p Eq. injection Eq as <-. now rewrite C0.
  - destruct (SelectFamilies.scalar_at md x (call_machine inner) st locals [] b [] (JRet src) m fuel u false Double src eq_refl X Input
      (fun n off _ T H => Homes _ _ n Double off Plan Ctx T (or_introl (eq_sym H))) ltac:(intros n ->;now left) Active Typed) as [z Word].
    destruct (return_load a inner (layout_of md) first rc u _ src z false "a"%string RAX
      (or_intror (or_intror (conj eq_refl eq_refl))) Word (proj1 Frame)) as (op & suf & args & Load & Safe & Step).
    set (line := ins0 (Layout.xmm_move Double) [reg (reg_name "a" false);reg "xmm0"]).
    assert (Decode : file_decode (output_lines os) line = Some (Extra (Scalar (ToXmm S64 RAX XMM0)))) by reflexivity.
    cbn [loads rret_value]. replace (rload rc src Double "a") with (rload rc src L "a") by reflexivity. rewrite Load.
    split; [exact Safe|]. intro h. rewrite Step. exists first. split; [apply rt_refl|]. left. split; [reflexivity|]. split.
    + exists (Extra (Scalar (ToXmm S64 RAX XMM0))). split; [exact Decode|]. intros; discriminate.
    + intro h'. set (v := set_reg S64 RAX (wrap S64 z) u).
      cbn [app to_xmm]. fold line. change (width false) with S64. fold v.
      rewrite (proj1 (scalar_progress a h' (S pc) _ _ v Decode)).
      exists first. split; [apply rt_refl|]. left. split; [reflexivity|].
      refine (Run _ (xmm_step (ToXmm S64 RAX XMM0) v) (Ret (WInt (wrap S64 z))) _ _ eq_refl eq_refl _ I _ _ Skip).
      * destruct Frame as (BP & SP & TP & Rest & Words). split; [exact BP|]. split; [exact SP|]. split; [exact TP|].
        split; [|exact Words]. intros reg CS Miss. specialize (Rest reg CS Miss). destruct reg;exact Rest.
      * destruct Exit. constructor;assumption.
      * exists st. split; [apply loses_same|].
        change (Semantics.step ge (mkConfig (Semantics.mkFrame (fn x) (view (lo_place (layout_of md) (fn x)) st) locals None
          (Exec b [] (JRet src))) [] m fuel) = Done (Ret (WInt (wrap S64 z)))).
        cbn -[value_x view invalidate_locals]. rewrite Kind. cbn -[value_x view invalidate_locals].
        assert (V : value_x ge (view (lo_place (layout_of md) (fn x)) st) Double src = Some (WInt (wrap S64 z))).
        { pose proof (input_value _ _ _ ge _ _ _ false Word) as Read. unfold value_x in *.
          destruct src as [n| |]; [destruct (lookup n (view (lo_place (layout_of md) (fn x)) st)) as [[i| |]|]| |contradiction]; discriminate || exact Read. }
        cbn -[value_x view] in V. rewrite V. cbn -[invalidate_locals]. unfold return_step. cbn [fr_locals c_frame c_mem]. now rewrite Pop.
      * apply SelectFileExit.single. split; [apply wrap_range|now split].
      * intros t Change Clear D C0 XM. split; [split; [exact Clear|]|discriminate].
        cbn [SelectAdapterExit.staged SelectAdapterExit.double_result]. rewrite get_set_reg_same by easy. rewrite XM.
        unfold v. cbn [xmm_step set_xmm xmm_bits]. rewrite get_set_reg_same by easy.
        destruct (xmm_eq XMM0 XMM0); try contradiction. now rewrite !wrap_wrap.
  - refine (Run _ _ RetVoid Frame Exit eq_refl eq_refl _ I _ _ Skip).
    + exists st. split; [apply loses_same|].
      change (return_step (mkConfig (Semantics.mkFrame (fn x) (view (lo_place (layout_of md) (fn x)) st) locals None
        (Exec b [] JRetVoid)) [] m fuel) RetVoid = Done RetVoid).
      unfold return_step. cbn [fr_locals c_frame c_mem]. now rewrite Pop.
    + intros [|dst kind|tuple] Shape; try discriminate. now exists [].
    + intros v Change Clear D C0 XM. split; [exact Clear|discriminate].
Qed.
