(** A function may pass a pointer that it never uses again. We show
    that the collector can still find it in the caller's frame when
    the other file starts running. *)

From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64Procedure Amd64Step
  Amd64AuditWorld Amd64NativeHeap Amd64Checks Amd64Survives Amd64File Amd64StaticUsesLines Amd64AllocatedHome
  Located LocatedAllocation Gimso SelectRep SelectStack SelectReturn SelectCall SelectInv SelectRetained SelectPacket
  OpenIR OpenLocated SelectImportRoots SelectImport SelectImportPacket SelectWire SelectRuntime SelectMap SelectMapOrigin
  SelectContext SelectCrossMap.
From Backend Require SelectRoots SelectFramedSafety SelectMixed SelectMixedWire SelectAuxOrigin.
Import ListNotations.
Local Open Scope Z_scope.

Lemma live_demands w md fr pl rc s before v K m ro :
  let f := lf_fn fr in let sy := Abi.module_symbols md in
  validated md -> In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  top v = frame_link rc s -> top v <> 0 -> loaded w v (saved_origin v) (entry_plan f pl) ->
  scan_shape w v (tls v) (stack v+8) (top v) (saved_origin v) ->
  frame rc s before -> SelectRep.intact rc s before v ->
  demands w md K m ro before fr (get_reg S64 RBP before) [] ->
  demands w md (live w K v m) m ro before fr (get_reg S64 RBP before) [].
Proof.
  intros f sy Valid Fn Plan Ctx Top NZ (Nonzero & _ & Listed & _ & Counts) [_ Scan] Frame Intact Old n p N Need Free Read d At.
  enough (Seen : traced_slot w v (saved_origin v) (word_at before (get_reg S64 RBP before-d))).
  { destruct (Old n p N Need Free Read d At) as [[[Native [Null|Keep]]|Redirect]|[FnPtr|[Opaque|(k & id & Cap & Eq & Held)]]];
      [left; left; auto| |left; now right|right; now left|right; right; now left|].
    2: { right. right. right. exists k,id. split; [exact Cap|]. split; [exact Eq|]. split; [exact Held|]. left. now rewrite <- Eq. }
    left. left. split; [exact Native|]. destruct Keep as (id & Cap & Keep). right. exists id. split; [exact Cap|]. split; [exact Keep|]. apply SelectRuntime.direct.
    assert (AddrId : addr id = word_at before (get_reg S64 RBP before-d)).
    { revert Cap. inversion Native as [|b obj Found]; intro Cap; [destruct (ro id); discriminate|]. unfold object_cap in Cap. destruct (ro id),(ro b); congruence. }
    now rewrite AddrId. }
  change (pm_lower (function_placement sy f) n = HSlot d) in At.
  unfold function_placement in At. rewrite Plan,Ctx in At. cbn [allocated_placement pm_lower] in At.
  unfold lower_home in At. destruct (has_home _ _ _) eqn:Has; [|discriminate].
  destruct (slot _ _) as [off|] eqn:Slot; [|discriminate]. injection At as Eq. subst off.
  assert (Physical : pm_lower (allocated_placement f pl rc) n = HSlot d).
  { cbn [allocated_placement pm_lower]. unfold lower_home. now rewrite Has,Slot. }
  unfold has_home in Has. apply Bool.andb_true_iff in Has as [Kept _]. apply existsb_exists in Kept as (q & Member & Eq).
  apply name_eqb_true in Eq. subst q.
  destruct (SelectRoots.ordinary_lower _ _ _ _ _ Valid Fn Plan Ctx N Member) as (off & Lower & i & Range & Address).
  rewrite Physical in Lower. injection Lower as Eq. subst off.
  assert (Ordinary : ordinary v (word_at v (saved_origin v)) i).
  { destruct Counts as (A & B & C). unfold ordinary. rewrite A,B,C. exact Range. }
  pose proof (current v (top v) (saved_origin v) NZ) as Here.
  destruct (Scan _ _ Here) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Access).
  exists (top v),(saved_origin v). split; [exact Here|]. split; [exact Nonzero|]. split; [exact Listed|].
  exists i. split; [exact Ordinary|]. split; [now apply Access|].
  replace (top v+16+8*i) with (at_slot s d) by (rewrite Top; unfold frame_link,at_slot; lia).
  rewrite (proj1 Frame). unfold word_at. apply read_at_agree. apply Intact. left. exists (KLower (KTmp n)),d. auto.
Qed.

Lemma paired_sources w F c :
  let v := call_machine c in let m := call_memory c in let f := call_function c in
  let env := Amd64AuditWorld.World v m (readonly F) (fun _ => CNone) in
  paired env (fun low cap => exists lw, incoming env low = Some lw /\
    home_lower w (live w (kept F) v m) m (readonly F) v lw cap) (args_of f) (bindings f (call_arguments c)) ->
  argument_sources w F c.
Proof.
  intros v m f env Packet. split.
  2: { intros n p k i Bound addr low At Read Cap _. specialize (Packet n).
       unfold f in Packet. rewrite At,Bound in Packet. destruct Packet as [_ (lw & Word & Home)].
       rewrite Cap in Home. destruct Home as [[[_ [E|(j & E & _)]]|(j & obj & _ & _ & _ & E & _)]|[(name & E & _)|[(z & E & _)|(tag & j & E & _ & _ & Trace)]]];
         try discriminate; try (destruct (readonly F j); discriminate).
       injection E as <- <-. exact Trace. }
  intros n p b Bound addr low At Read Cap _. specialize (Packet n). unfold f in Packet. rewrite At,Bound in Packet.
  destruct Packet as [_ (lw & Word & Home)]. change (incoming env low = Some (Values.addr b)) in Read.
  rewrite Read in Word. injection Word as Eq. subst lw. rewrite Cap in Home.
  destruct Home as [[[_ [Bad|(i & E & _ & Trace)]]|(d & obj & _ & _ & _ & Eq & Ne & _)]|[(name & Bad & _)|[(z & Bad & _)|(k & i & Bad & _)]]]; [|assert (i = b) by (unfold object_cap in E; destruct (readonly F i),(readonly F b); congruence); subst i; exact Trace| | | |].
  - unfold object_cap in Bad. destruct (readonly F b); discriminate.
  - unfold object_cap in Eq. destruct (readonly F b),(readonly F d); congruence.
  - unfold object_cap in Bad. destruct (readonly F b); discriminate.
  - unfold object_cap in Bad. destruct (readonly F b); discriminate.
  - unfold object_cap in Bad. destruct (readonly F b); discriminate.
Qed.

Lemma sources_from_live w F c rc s before e args zs :
  let v := call_machine c in let m := call_memory c in let f := call_function c in
  SelectMixed.mixed rc s before e (home_lower w (live w (kept F) v m) m (readonly F) v) args (call_arguments c) zs ->
  map fst (fn_params f) = map arg_class args ->
  SelectMixedWire.packet (Abi.fast_args args) zs v (stack v+8) -> argument_sources w F c.
Proof.
  intros v m f Given Params Input. apply paired_sources. eapply import_received; eassumption.
Qed.

Lemma smaller_map w F inner md o : let v := call_machine inner in let base := call_machine o in
  provenance w md o F inner -> SelectFramedSafety.valid_context w F inner -> entered F w inner ->
  mapped_slots w base (live w (kept F) v (call_memory inner)) (call_memory inner) v.
Proof.
  intros v base (_ & _ & Base & _ & _ & _ & _ & Pages & _) (_ & _ & _ & Scan) (_ & _ & _ & _ & _ & _ & Thread & _).
  split; [exact Pages|]. rewrite Base in Thread,Scan. fold v base in Thread,Scan.
  assert (Eq : top_link base v = top v) by (change (top_link base v = top_link v v); unfold top_link; now rewrite Thread).
  unfold SelectFramedSafety.context_slots in Scan. rewrite Eq in Scan |- *.
  destruct Scan as (Shape & Words & Rows & Cover). unfold live,saved_origin.
  destruct (Z.eqb_spec (top v) 0) as [Zero|NZ].
  - split; [|split]; intros p q Path; exfalso; clear -Zero Path; induction Path; auto.
  - split; [exact (proj2 (scan_small _ _ _ _ _ _ _ (conj Shape Words)))|]. split; [|exact Cover].
    eapply SelectAuxOrigin.scan_aux; [|reflexivity|reflexivity|reflexivity|exact Shape|exact Rows].
    pose proof (get_reg_range S64 RSP base). unfold stack. lia.
Qed.
