(** The caller checks the function address, saves it on the stack,
    and then checks the signature. We show that saving the address
    cannot overwrite the signature that the caller is about to read. *)

From Backend Require PacketSave RootRecovery BufferedFrame RootSegment LocalNamedPath.
From Backend Require Import SelectStack.
From Backend Require BufferedBase BufferedOrigin FixedSender BufferEntry BufferedSegment.
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Text Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64ProcedureLoop Amd64StaticUsesLines Amd64AuditCompiler Amd64LoopGuard Amd64File
  Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectALU SelectSpill
  SelectFootprint SelectFastGuard SelectFastSetup SelectFastWindow SelectAccessStep SelectDriver SelectInv SelectFlow
  SelectLiveness SelectAuxSlot SelectCall SelectInvoke SelectRouting.
From Backend Require SelectRuntime SelectRetained SelectSpanGuard SelectMismatch SelectImport SelectImportRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** Both the comparison and the slow call read the selected header.
    A generic adapter supplies its own zero tag without a fast entry. *)
Lemma read_tag w rt n base tag entry : SelectRuntime.honest w rt ->
  SelectRuntime.function_lower w n = Some base ->
  (SelectRuntime.fast_object w n = Some (tag,entry) \/ (tag = 0 /\ SelectRuntime.fast_object w n = None /\
    exists generic, SelectImport.generic_header w base generic)) ->
  forall v m, SelectRuntime.represents_memory w v m ->
    accessible S64 (base+16) v = true /\ SelectRuntime.word_at v (base+16) = tag.
Proof.
  intros Honest Lower Row v m Hist. destruct Row as [Fast|(-> & _ & generic & _ & Read)].
  - destruct (SelectRuntime.linked_fast _ _ Honest _ _ _ Fast) as (base' & generic & Pin & _ & _ & Read).
    rewrite Lower in Pin. injection Pin as <-. destruct (Read _ _ Hist) as (_ & _ & Map & Tag & _). now split.
  - destruct (Read _ _ Hist) as (Map & Tag & _). now split.
Qed.

Lemma fast_prefix {OutsideStep : OpenIR.effect} {how:BufferedOrigin.binding} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) c inner s l next u pl rc d p n base sig tag entry dst
    pc b idx (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let lines := prefix rc b idx p sig in let last := (pc + List.length lines)%nat in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge -> SelectRuntime.honest w rt ->
  BufferedBase.setup w md c inner -> BufferedBase.anchor w md os a how c inner u -> reached md ge c l -> active_frame w md os a inner s l u ->
  FixedSender.backed c u -> SelectRetained.resident w md c l u -> local_path ge (layout_of md) [] l next ->
  lc_mem next = lc_mem l -> lc_callers next = lc_callers l -> lf_fn (lc_frame next) = f ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  only_ghosts (lf_store (lc_frame l)) (lf_store (lc_frame next)) ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body pm rc s (lf_store (lc_frame l)) u -> aux_slot rc pm d = true -> slot (rc_cx rc) KAux = Some d ->
  SelectLocalState.live w md c l u -> pending_locals next = pending_locals l ->
  pair_input rc s u (Tmp p) base base -> function_header u base ->
  symbol_address rt (function_object_symbol (name_text n)) = Some (base-16) ->
  SelectRuntime.function_lower w n = Some base ->
  (SelectRuntime.fast_object w n = Some (tag,entry) \/ (tag = 0 /\ SelectRuntime.fast_object w n = None /\
    exists generic, SelectImport.generic_header w base generic)) ->
  (tag <> sig -> 0 <= sig < size_modulus S64 /\
    label_pc (output_lines os) (local_label (rc_cx rc) b (decimal idx) "generic") = Some dst /\ cuts os md dst = false) ->
  placed_at (output_lines os) pc lines -> (forall j, (pc < j <= last)%nat -> cuts os md j = false) ->
  reaches route c pc u ->
  (forall v, reaches route c (if tag =? sig then last else dst) v ->
    active_frame w md os a inner s next v -> FixedSender.backed c v -> SelectRetained.resident w md c next v ->
    SelectLocalState.live w md c next v -> BufferedBase.anchor w md os a how c inner v -> contents s v d = base -> run_by route (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.checked OutsideStep w ge) ge (layout_of md) (cuts os md) after c false next
      (if tag =? sig then last else dst) v) ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.checked OutsideStep w ge) ge (layout_of md) (cuts os md) after c false l pc u.
Proof.
  intros f sy pm lines last V Plain Reads Env Honest Ready Anchor Path State Back Roots Steps Mem CS Fn Locals First Last Ghost
    Plan Ctx Body Aux Slot Alive Pending Pair Header Link Lower Row Branch Here Inside Reach Exit.
  set (result := BufferedBase.checked OutsideStep w ge) in *.
  pose proof (BufferedBase.local OutsideStep w ge) as LocalExit.
  pose proof (BufferedBase.public _ _ _ _ Ready) as Public.
  pose proof (BufferedBase.preserve _ _ _ Public) as Preservation.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (aux_slot_ok _ _ _ _ _ Aux Area) as [Safe _].
  pose proof (read_tag _ _ _ _ _ _ Honest Lower Row) as Read.
  destruct (current_call w md os a inner s f (lc_callers l) (SelectInv.continuation _ _ _ _ _ _ _ _ State)) as (parent & Eq & Borrow).
  set (label := local_label (rc_cx rc) b (decimal idx) "generic") in *.
  set (post := fun dest l' v => dest = (if tag =? sig then None else Some (Named label)) /\ l' = next /\ active_frame w md os a inner s next v /\
    FixedSender.backed c v /\ SelectRetained.resident w md c next v /\ SelectLocalState.live w md c next v /\ BufferedBase.anchor w md os a how c inner v /\ contents s v d = base).
  assert (Nonempty : lines <> []).
  { unfold lines,prefix,guard_lines. intros E. apply app_eq_nil in E as [_ E]. discriminate. }
  assert (Run : fragment result a parent ge (layout_of md) post lines pc l u).
  { pose proof (guard a parent (layout_of md) l rc u p n base d) as Guard. cbn zeta in Guard. rewrite <- Eq in Guard.
    specialize (Guard Area (proj1 (body_frame _ _ _ _ _ Body)) Pair Header Link Slot Safe).
    unfold lines,prefix. eapply SelectSpanGuard.prefix_trace; [exact Guard|]. intros t (v & Same & C & ->).
    destruct (PacketSave.saved_guard w md os a ge c inner s l next u v pl rc d base V Plain Reads Env Ready Path State Back Roots Steps
      Mem CS Fn Locals First Last Ghost Plan Ctx Body Aux Same (SelectRuntime.linked_origins _ _ Honest) Slot Alive Pending) as (At & Back' & Live & Cells & Local & Word).
    set (t := set_bytes (write_at S64 (bytes v) (at_slot s d) base) v) in *.
    pose proof Live as (K & ro & arrays & Heap & _).
    destruct (Read _ _ (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap)) as [Map Tag].
    refine (SelectMismatch.dispatch a parent ge (layout_of md) l _ t n base sig tag label dst _ next post
      Link (proj1 Header) C Map Tag _ (local_run _ _ _ _ _ Steps) _).
    { intro Diff. destruct (Branch Diff) as [Fits [Target _]]. auto. }
    intros z Preserve.
    split; [reflexivity|]. split; [reflexivity|]. pose proof Preserve as (Bytes & Mapped & Reg).
    split.
    - destruct (suspended_at _ _ _ _ _ _ _ _ At) as (ls & Chain & _).
      destruct (BufferedBase.limits _ _ _ Public) as (_ & Apart & _).
      destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & TLS).
      destruct (BufferedBase.private_root _ _ _ _ Ready) as (Below & _ & Thread & Limit & _).
      eapply keep_frame_metadata; [intros x _; now rewrite Bytes,Mapped|lia|exact At| |reflexivity|exact Mapped|reflexivity|intros x _; now rewrite Bytes].
      destruct (here _ _ _ _ _ _ _ _ At) as (plan & ctx & P & A & H). exists plan,ctx. split; [exact P|].
      split; [exact A|exact (preserve_body _ _ _ _ _ _ Preserve H)].
    - split; [unfold FixedSender.backed; rewrite Mapped; exact Back'|]. split.
      + eapply RootRecovery.register_roots; [exact Preservation|exact Live|intros x E; now elim (Last x E)|exact Bytes|exact Mapped|].
        apply Reg; [now left|discriminate].
      + split.
        * unfold SelectLocalState.live,SelectLocalState.uninstalled_at,SelectLocalState.installed_at. cbn zeta.
          rewrite Bytes,(Reg RBP ltac:(now left) ltac:(discriminate)). exact Cells.
        * split.
          { apply (BufferedFrame.carry _ _ _ _ _ _ _ _ _ Anchor).
            pose proof (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor) as (_ & _ & _ & _ & _ & _ & Intact).
            intros x X. rewrite Bytes,Local; [now apply Intact|].
            destruct (bounds_at _ _ _ _ _ _ _ _ State). unfold BufferedFrame.window in X. lia. }
          unfold contents in Word |- *. rewrite Bytes,Word. apply wrap_small. pose proof (proj1 Header). change (0 <= base < 2^64). lia. }
  assert (Inner : fragment result a inner ge (layout_of md) post lines pc l u).
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|].
    destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _). rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  destruct (BufferedBase.lookup _ _ _ _ how _ _ _ Anchor) as (apc & PC & Found).
  pose proof (BufferedSegment.adapter_fragment LocalExit c inner a ge (layout_of md) _ _ _ _ _ apc
    (BufferedBase.private_root _ _ _ _ Ready) ltac:(now rewrite PC) Inner) as Outer.
  assert (Open : cuts os md last = false).
  { apply Inside. unfold last. destruct lines; [contradiction|cbn [List.length]; lia]. }
  assert (Stay : stays_on route lines).
  { intros x X t. unfold lines,prefix,guard_lines,rflight_load in X.
    repeat rewrite in_app_iff in X. destruct X as [[[Load|LowerLoad]|[Test|Store]]|Compare].
    - unfold rload,with_slot in Load. destruct (nm_find p (rc_reg rc)); [|destruct (slot (rc_cx rc) (KTmp p))];
        destruct Load as [<-|[]]; apply ordinary_here; discriminate.
    - unfold rlower_load,lower_load,slot_load,with_slot in LowerLoad. destruct (slot (rc_cx rc) (KLower (KTmp p)));
        destruct LowerLoad as [<-|[]]; apply ordinary_here; discriminate.
    - repeat destruct Test as [<-|Test]; try contradiction; apply ordinary_here; discriminate.
    - unfold slot_store,with_slot in Store. rewrite Slot in Store. destruct Store as [<-|[]]. apply ordinary_here; discriminate.
    - destruct Compare as [<-|[<-|[<-|[]]]]; apply ordinary_here; discriminate. }
  destruct lines; [contradiction|].
  refine (RootSegment.placed_local route c ge (layout_of md) (cuts os md) after _ last l _ _ _ _ _
    Stay (rt_refl _ _ _) Here eq_refl ltac:(intros; apply Inside; lia)
    (LocalNamedPath.follows_by a ge (layout_of md) c (result:=result) route post _ _ _ _ _ Stay Here eq_refl Reach Outer)).
  intros dest l' t j _ [(-> & -> & At & B & R & Cells & Kept & Word) Follow] To.
  specialize (Follow j To).
  destruct (Z.eqb_spec tag sig) as [Same|Diff].
  - change (j = last) in To. rewrite To in Follow |- *. rewrite Open. now apply Exit.
  - change (label_pc (output_lines os) label = Some j) in To.
    destruct (Branch Diff) as [_ [Target Interior]]. rewrite Target in To. injection To as <-. rewrite Interior. now apply Exit.
Qed.
