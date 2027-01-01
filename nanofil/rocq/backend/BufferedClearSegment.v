(** A failed [[check]] stops before the program calls the collector.
    On success, the collector must keep the destination alive even if
    it drops other objects. The check still names that pointer until
    the processor finishes both writes. *)
From Backend Require BufferedClearAfter.
From Backend Require BufferedAccess BufferedBase BufferedFrame FixedSender.

From Stdlib Require Import List ZArith Relations Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64File Amd64Checks Amd64AuditCompiler Amd64StaticUsesLines Amd64NativeHeap Amd64Published Amd64AllocatedHome
  Amd64Compiled Amd64Labels Amd64PointerCheck Located LocatedAllocation SelectRep SelectFile SelectFragment
  SelectRetained SelectFootprint SelectInv SelectFlow SelectCompare SelectDriver SelectRuntimePoll SelectLiveness
  SelectMoves SelectAuxSlot SelectClearTrace SelectClearPayload SelectStoreState SelectStoreSlow SelectStoreInterval
  Emit SelectWindows SelectStoreBarrier SelectScalar SelectAccessPath SelectAccessRun SelectAccessSource SelectReturn SelectLet Gimso SelectMap SelectMapLocal.
From Backend Require Import LocatedTyped SelectClearForm SelectLoad SelectLoadForm SelectStoreMoves.
From Backend Require SelectPollFrame Amd64NativeReuseSetup SelectLocalHeapWrite SelectLocalState SelectAuxCut SelectLocalJump.
From Backend Require Import SelectRouting SelectClearStep SelectAtomicPayload.
From Backend Require Import SelectClearSegment Amd64Survives SelectStack RootAccessPath RootAccessRun.
From Backend Require RootSaved RootKind RootPollRun ProviderRoot ProviderLoan ColdOrigin BufferEntry PacketTransfer PacketRoot RootReport SelectAuxPrivate.
From Backend Require Import BufferedStoreState BufferedStoreSlow BufferedStoreMoves BufferedStoreInterval BufferedClearPayload BufferedAtomicPayload.
From Backend Require BufferedStoreRetained SelectLiveness.
Import ListNotations.
Local Open Scope Z_scope.
Theorem clear_segment_with source (proof : supplies source) {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : RootReport.accepts result) w md os {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge rep x c inner s st locals cs b lead locs
    trail rest j m fuel u K ro arrays p addr d atomic cap q n block index pc side prior :
  let f := fn x in let rc := context x in let lo := layout_of md in let pm := lo_place lo f in
  let raw := RawStorePointer 0 n (Tmp q) (pointer_effects atomic) in
  let ins := original_guard q p side 8 Write 8 prior :: locs ++ raw :: trail ++ rest in
  let first := cursor f st locals cs b (lead ++ ins) j m fuel in
  let l := cursor f st locals cs b ins j m fuel in
  let base := read_at S64 (bytes u) (get_reg S64 RBP u - d) in
  let tail := store_lines atomic rc block index n p in
  let lines := checked_lines rc p None side 8 Write 8 tail in let endpc := (pc + length lines)%nat in
  let cut := cuts os md in let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rep c in
  program_ok md ge -> SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> In x (items md) -> In (IFunc f) md ->
  BufferedAccess.setup w md c inner -> surviving (call_machine c) (call_machine inner) -> BufferedFrame.intact c inner u -> returns_outside a c /\ BufferedBase.support w md os a mode c ->
  SelectLiveness.body_history md l -> BufferedStoreRetained.pointer w c ->
  (atomic = true -> BufferedBase.setup w md c inner /\ reached md ge c l) -> reaches mode c pc u ->
  Abi.lower_function (Abi.module_symbols md) f = Some (lowered x) -> allocated_context (Abi.module_symbols md) f (lowered x) = Some rc ->
  SelectPollFrame.check pm rc = true -> In (mkKind 8 true 8) (access_check_kinds (pl_blocks (lowered x))) ->
  active_frame w md os a inner s first u -> body pm rc s st u -> FixedSender.backed c u ->
  retained_on w md c l u K ro arrays -> demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
  suspended_demands w md c l u K ro -> mapped_slots w (call_machine c) K m u ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  local_roots w md c l u K ro -> SelectLocalState.live w md c first u ->
  (if atomic then true else match slot (rc_cx rc) KAux with Some aux => aux_slot rc pm aux | None => false end) = true ->
  slot (rc_cx rc) (KLower (KTmp p)) = Some d -> slot_access rc (PacketTransfer.physical c) s m u d S64 Read ->
  saved_source x p = true -> In (p,P) (pm_temps pm) -> pm_lower pm p = HSlot d ->
  lookup p (view pm st) = Some (WPtr (mkPtr addr cap)) -> st (pm_lower pm p) = CCap cap ->
  read_temp pm st p P = Some (WPtr (mkPtr addr cap)) ->
  prepared_insts lead = [] -> prepared_insts locs = [] -> prepared_insts trail = [] ->
  In (q,A) (pm_temps pm) -> pm_home pm q = HGhost q false -> (forall k, In (q,k) (pm_temps pm) -> k = A) ->
  source md ge l side prior -> placed_at (output_lines os) pc lines -> (forall i, (pc < i < endpc)%nat -> cut i = false) ->
  stored_source x n -> (forall z, local_path ge lo [] l z -> located_operands lo z) ->
  (forall last t value tag, let next := cursor f last locals cs b rest j (pointer_write atomic m addr value tag) fuel in
    local_path ge lo [] l next -> BufferedFrame.intact c inner t -> FixedSender.backed c t -> active_frame w md os a inner s next t -> resident w md c next t ->
    SelectLocalState.live w md c next t ->
    run (cut endpc) next endpc t) -> run false first pc u.
Proof.
  intros f rc lo pm raw ins first l base tail lines endpc cut run Program Honest Built Labels X Fn Ready Prior Intact Outside History Stable Atomic Machine
    Plan Ctx Poll Kind Active Body Back H LiveNow Parents Scanned Free Excluded Locals Spare Lower Access Saved Member LP Input Low Bits
    Lead Skip Trail Q Ghost Class Earlier Here Inside Source Typed Exit.
  pose proof (BufferedAccess.public _ _ _ _ Ready) as Initial.
  pose proof (BufferedAccess.preserve _ _ _ Initial) as Preserve.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & TLS & Lim & Top & _).
  destruct (BufferedAccess.limits _ _ _ Initial) as (LowStack & Separate & _).
  assert (Physical : preservation w md (PacketTransfer.physical c)) by (destruct Preserve; constructor; assumption).
  pose proof (conj Physical LowStack) as Loan.
  assert (Frame : rc_framed rc = true) by (unfold SelectPollFrame.check in Poll; repeat apply andb_prop in Poll as [Poll _]; exact Poll).
  assert (Inventory : pm_temps pm = function_temps f) by (unfold pm,lo,layout_of; now rewrite LocatedNeed.allocated_inventory).
  assert (Use : In p (next_uses (lf_at (lc_frame l)))) by
    exact (SelectAccessPath.checked_use pm p p None [] q side 8 Write 8 prior (locs ++ raw :: trail ++ rest) b j eq_refl).
  pose proof Member as PI. rewrite Inventory in PI.
  destruct (named_operand w md rt K m ro u (lc_frame l) p _ d Honest LiveNow PI Use Bits LP) as [Root Link].
  assert (Pm : pm = allocated_placement f (lowered x) rc).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (RoomP : forall e, pm_home pm p = HSlot e -> slot_ok rc s u e).
  { intros e E. rewrite Pm in E. eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P e Plan Ctx); [exact PI|now left]. }
  destruct (saved_move a (PacketTransfer.physical c) lo first x pm s st u p addr cap Pm Saved (BufferedClearAfter.loan_bounds _ _ _ _ _ Ready (bounds_at _ _ _ _ _ _ _ _ Active))
    (or_introl Body) RoomP Bits) as [Move Fits].
  pose proof (retained_heap _ _ _ _ _ _ _ _ H) as Heap.
  destruct (access_path_by source proof ge md f st locals cs b [] locs (raw :: trail ++ rest) j m fuel p p None 0 q addr cap side 8 Write 8 prior
    K ro arrays u base Earlier Heap Root eq_refl eq_refl Skip eq_refl
    Input Low Fits ltac:(lia) Q Class Ghost Inventory) as [Half Path].
  refine (RootAccessRun.checked_prefix_by Failure os md x a mode ge lo rep w c s first l u K ro arrays p addr d None 0 cap side 8 Write 8 pc tail
    Built Labels X (SelectPanic.framed_link _ Frame) Kind
    (RootAccessRun.report_at w md os a (PacketTransfer.physical c) inner s first u K m ro (lc_frame l) p _ d _ _ _ _ Loan TLS Active Plan Ctx Body LiveNow PI Use Bits LP)
    (ProviderLoan.retained _ _ _ _ _ _ _ _ H) Root Link Move Lower Access (skip_locations _ _ _ _ _ _ _ _ _ _ _ _ Lead) Half _ Here Inside _ _).
  - unfold supported_check. intuition lia.
  - intros why Fail. exact (Path _ Fail).
  - intros i v Pass Placed End Bytes Map Addr C Keep Advance Continue. rewrite Continue by (destruct atomic; discriminate).
    destruct (Path ok Pass) as (last & Check & Only & Word).
    cbn [SelectAccessStep.index_base] in Word.
    change (access_res m (raw_address addr 0) cap 8 Write 8 = Some ok) in Pass. rewrite Fits in Pass,Word.
    destruct (retained_range K m ro arrays u base cap addr 8 Write 8 Heap Root ltac:(lia) Pass) as (ident & obj & EqBase & Kept & Found & Lo & Hi & Cap).
    rename base into lw, ident into base. rewrite EqBase in Lo.
    change (cap = object_cap base (ro base)) in Cap. subst cap.
    assert (RW : ro base = false).
    { destruct (ro base) eqn:R; [|reflexivity]. unfold object_cap in Pass.
      unfold access_res,cap_access_res in Pass. change (object_region base (m_regions m) = Some obj) in Found.
      rewrite Found in Pass. destruct (_ && _)%bool; discriminate. }
    unfold object_cap in Input,Bits,Pass,Word. rewrite RW in Input,Bits,Pass,Word.
    assert (Alive : r_life obj = Live).
    { destruct (r_life obj) eqn:E; [reflexivity|]. pose proof (freed_end _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ Kept Found) E). lia. }
    assert (Pos : pointer_position (Values.addr base) obj addr) by (split; [exact Lo|split; [exact Hi|exact (access_aligned _ _ _ _ _ _ Pass)]]).
    assert (Site : store_site_by a mode w md c inner f (lowered x) rc base m).
    { destruct Program as (Valid & Plain & Reads & Env). constructor; try assumption.
      - exists os. auto.
      - now exists obj. }
    pose proof (Keep pm s st Body) as Before.
    assert (Rep : SelectRep.active md s l v) by (exists (lowered x),rc; auto).
    assert (State : active_frame w md os a inner s l v).
    { destruct (suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & _).
      destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
      eapply keep_frame_metadata; [intros y _; now rewrite Bytes,Map|lia|exact Active|exact Rep|reflexivity|exact Map|reflexivity|intros y _; now rewrite Bytes]. }
    assert (KeptSave : BufferedFrame.intact c inner v) by (unfold BufferedFrame.intact; now rewrite Bytes).
    assert (Hv : retained_on w md c l v K ro arrays).
    { eapply retained_change_by; [exact Preserve|exact H|exact Map|]. intros y _. now rewrite Bytes,Map. }
    assert (Wait : suspended_demands w md c l v K ro).
    { destruct (suspended_at _ _ _ _ _ _ _ _ Active) as (ls & Chain & Callers).
      assert (Swap : forall t, suspended_demands w md c l t K ro <-> suspended_demands w md inner l t K ro).
      { intros. unfold suspended_demands. cbn zeta. unfold top_link in Top |- *. now rewrite TLS,Top. }
      apply Swap in Parents. apply Swap.
      eapply local_callers; [exact Chain|exact Callers|exact (chain_bytes _ _ _ _ _ _ _ Chain Bytes)|
        exact (here _ _ _ _ _ _ _ _ Active)|exact Rep|reflexivity|reflexivity|apply same_rows|intros y _; now rewrite Bytes|
        intros y _; now rewrite Bytes,Map|exact Parents]. }
    assert (Current : demands w md K m ro v (lc_frame l) (get_reg S64 RBP v) []).
    { rewrite (proj1 (body_frame _ _ _ _ _ Before)). eapply slot_demands with (u:=u).
      - intros name k off _ _. unfold contents. now rewrite Bytes.
      - intros y _. now rewrite Bytes,Map.
      - rewrite <- (proj1 (body_frame _ _ _ _ _ Body)). exact LiveNow. }
    assert (Dest : forall J, demands w md J m ro v (lc_frame l) (get_reg S64 RBP v) [] -> J base).
    { intros J Need. destruct (named_operand w md rt J m ro v (lc_frame l) p _ d Honest Need PI Use Bits LP) as [R _].
      unfold SelectRuntime.word_at in R. rewrite Bytes,(proj1 (body_frame _ _ _ _ _ Before)),<- (proj1 (body_frame _ _ _ _ _ Body)) in R.
      destruct R as [[[_ [Bad|Good]]|(b' & o & F & Dead & _ & Eq & _)]|[(fn & Bad & _)|[(opaque & Bad & _)|(k & id & Bad & _)]]]; try discriminate.
      { destruct Good as (key & G & Jk). cbn [ptr_cap] in G. unfold object_cap in G. destruct (ro key); congruence. }
      cbn [ptr_cap] in Eq. unfold object_cap in Eq. destruct (ro b'); [discriminate|]. injection Eq as <-.
      change (object_region base (m_regions m) = Some obj) in Found. congruence. }
    destruct atomic.
    { unfold tail,store_lines in End,Placed. rewrite atomic_length in End. change (i + 6 = endpc)%nat in End.
      assert (Order : (pc <= i)%nat).
      { unfold endpc,lines,checked_lines in End. rewrite !length_app in End. unfold tail,store_lines in End. rewrite atomic_length in End. lia. }
      assert (Pending : pending_store a w md c inner s l base ro K arrays v).
      { rewrite (proj1 (body_frame _ _ _ _ _ Before)) in Current,Dest. constructor; try assumption.
        - eapply normalize with (st:=st); [exact Ready|exact State|reflexivity].
        - intros y Lent. rewrite Map. now apply Back.
        - exact (same_words _ _ _ _ _ _ Bytes Map Scanned).
        - now rewrite Bytes.
        - split; [split; [exact (proj1 Excluded)|exact (SelectAuxCut.registers _ _ _ _ _ _ _ _ Bytes Map (eq_trans (proj1 (body_frame _ _ _ _ _ Before)) (eq_sym (proj1 (body_frame _ _ _ _ _ Body)))) (proj2 Excluded))]|].
          split; [|discriminate]. eapply RootPollRun.cross; [exact Active|exact Locals|discriminate|discriminate|reflexivity|reflexivity|reflexivity|reflexivity| | |exact Rep].
          + intro Once. symmetry. exact (skip_declarations _ _ Lead).
          + intros pl r g P Context e Good _ _. unfold contents. now rewrite Bytes. }
      destruct (Atomic eq_refl) as [Setup Reach].
      refine (atomic_payload_by w md os a mode ge rep x c inner s st last locals cs b ins trail rest j m fuel v K ro arrays p addr base obj q n block index i
        Site Setup (proj2 (proj2 (proj2 Program))) Reach Pending _ (eq_trans C EqBase) Found Pos RW Pass Trail Ghost Class Check Only Word Fits
        (Advance Machine) Placed _ Source (fun _ => Typed _ Check) _).
      - now rewrite Fits in Addr.
      - intros k Range. apply Inside. lia.
      - intros out value tag next More SafeSave Backed After Resident Words. rewrite <- End in Exit.
        apply (Exit _ out value tag More SafeSave Backed After Resident).
        eapply SelectLocalHeapWrite.heap_write; [exact Locals|exact (proj1 (body_frame _ _ _ _ _ Body))|exact (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ After))|exact Plan|exact Ctx|exact (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)| | |exact (proj1 Excluded)|exact Kept|exact Found|reflexivity|].
        + intros e Good Unused Ne. assert (At : slot_ok rc s v e) by (destruct Good; constructor; try assumption; unfold accessible; now rewrite Map).
          rewrite (Words e At Unused Ne). unfold contents. now rewrite Bytes.
        + exact (access_declarations lead p p None [] q side 8 Write 8 prior locs raw trail rest Lead eq_refl Skip Trail I).
        + intros y Away. cbn [pointer_write store_atomic store_bytes m_bytes m_aux].
          destruct (Z.eqb_spec y addr); [lia|]. destruct (_ && _) eqn:Test; [|now split].
          rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Test. lia. }
    cbn [store_lines] in tail. destruct (slot (rc_cx rc) KAux) as [aux|] eqn:Aux; [|discriminate].
    destruct (aux_slot_ok _ _ _ _ _ Spare (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)) as [Safe Apart].
    unfold tail in Placed,End. destruct (Amd64NativeReuseSetup.placed_split _ _ _ _ Placed) as [Helpers Payload].
    rewrite length_app,helper_length in End. rewrite helper_length in Payload.
    change (i + (19 + length (clear_lines rc block index n p)) = endpc)%nat in End.
    assert (Order : (pc <= i)%nat).
    { unfold endpc,lines,checked_lines,tail in End. rewrite !length_app,helper_length in End. lia. }
    refine (store_interval_by a c inner ge mode rep i v w md K ro arrays s f st locals cs b ins j m fuel (lowered x) rc base block index
      n (Tmp p) aux Site State KeptSave _ Hv Current Wait (same_words _ _ _ _ _ _ Bytes Map Scanned) _ _ _ _ Dest (eq_trans C EqBase) Aux Safe Apart _ Labels (Advance Machine) Helpers _ _).
    + intros y Lent. rewrite Map. now apply Back.
    + now rewrite Bytes.
    + split; [exact (proj1 Excluded)|]. exact (SelectAuxCut.registers _ _ _ _ _ _ _ _ Bytes Map (eq_trans (proj1 (body_frame _ _ _ _ _ Before)) (eq_sym (proj1 (body_frame _ _ _ _ _ Body)))) (proj2 Excluded)).
    + eapply RootPollRun.cross; [exact Active|exact Locals|discriminate|discriminate|reflexivity|reflexivity|reflexivity|reflexivity| | |exact Rep].
      * intro Once. symmetry. exact (skip_declarations _ _ Lead).
      * intros pl r g P Context e Good _ _. unfold contents. now rewrite Bytes.
    + eapply SelectAuxPrivate.keep_headers; [|exact (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)|].
      { eapply (SelectAuxPrivate.live_headers w md c first s u (lowered x) rc); [exact Locals|exact (here _ _ _ _ _ _ _ _ Active)|discriminate|exact Plan|exact Ctx]. }
      intros e Good _ _. unfold contents. now rewrite Bytes.
    + destruct n as [name| |]; [|exact I|contradiction].
      unfold stored_source,saved_source in Source. fold rc in Source. cbn zeta in Source.
      rewrite !andb_true_iff in Source. destruct Source as [[InT Has] Good]. apply temp_member in InT.
      destruct (slot (rc_cx rc) (KLower (KTmp name))) as [off|] eqn:LowSlot; [|discriminate].
      exists off. split; [exact LowSlot|].
      eapply (slots _ _ _ _ _ _ _ _ State _ _ name P off Plan Ctx); [exact InT|].
      right. split; [reflexivity|]. change (HSlot off = pm_lower (allocated_placement f (lowered x) rc) name).
      cbn [allocated_placement pm_lower].
      unfold lower_home. unfold SelectLoadForm.kept in Has. unfold f. now rewrite Has,LowSlot.
    + intros k Range. apply Inside. lia.
    + intros t J arr _ Running Protected Stack Ret Now Older Rows Lock Private Used NZ Array Slots Other.
      assert (Base : contents s t d = Values.addr base).
      { rewrite (Slots p P d Member (or_intror (conj eq_refl (eq_sym LP)))).
        unfold contents,at_slot. rewrite <- EqBase. unfold lw. rewrite Bytes,(proj1 (body_frame _ _ _ _ _ Body)). reflexivity. }
      refine (BufferedClearPayload.clear_payload_by w md os a mode ge rep x c inner s st last locals cs b ins trail rest j m fuel t J ro arr p d aux addr
        base obj q n block index (i+19)%nat Program (SelectRuntime.linked_origins _ _ Honest) Fn Ready Prior Protected Stable History Plan Ctx Frame Running Stack Ret Now Older Rows Lock Used Found Alive
        Pos NZ RW Pass Aux Spare Array Lower Base Saved Member LP Use Input Bits Trail Ghost Class Check Only Word Fits Payload _ Source (Typed _ Check) Private _).
      * intros k Range. apply Inside. change (i+19 <= k < i+19+length (clear_lines rc block index n p))%nat in Range. lia.
      * intros out value tag next More SafeSave Backed After Resident Words. rewrite <- End,Nat.add_assoc in Exit.
        apply (Exit _ out value tag More SafeSave Backed After Resident).
        eapply SelectLocalHeapWrite.heap_write; [exact Locals|exact (proj1 (body_frame _ _ _ _ _ Body))|exact (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ After))|exact Plan|exact Ctx|exact (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)| | |exact (proj1 Excluded)|exact Kept|exact Found|reflexivity|].
        -- intros e Good Unused Ne. assert (At : slot_ok rc s v e).
           { destruct Good. constructor; try assumption. unfold accessible. now rewrite Map. }
           destruct (Other e At Ne) as [Safe' Eq]. rewrite (Words e Safe' Unused Ne),Eq. unfold contents. now rewrite Bytes.
        -- exact (access_declarations lead p p None [] q side 8 Write 8 prior locs raw trail rest Lead eq_refl Skip Trail I).
        -- intros y Away. unfold pointer_write,store_aux,store_bytes. cbn [m_bytes m_aux].
           destruct (Z.eqb_spec y addr); [lia|]. destruct (_ && _) eqn:Test; [|now split].
           rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Test. lia.
Qed.

Definition clear_segment_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (Failure : RootReport.accepts result)
    w md os {rt} (a : addresses rt (output_lines os)) :=
  clear_segment_with reuse_at ordinary_guard (OutsideStep:=OutsideStep) Failure w md os a.
