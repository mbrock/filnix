(** An ordinary pointer store may call the collector before reloading
    both operands. The allocator protects their addresses and reserves
    a separate slot for the [[aux]] array. An atomic store calls the
    runtime directly and never uses that slot. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout Emit EmitInst Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64Compiled Amd64AuditEffect
  Amd64Guarded Amd64Word Amd64Frame Amd64EmitFrame Amd64AllocatedState Amd64Callee
  Located LocatedAllocation SelectDriver SelectAccessSource SelectLoadForm SelectAccessInputs
  SelectClearStep SelectClearForm SelectLayout SelectWindows SelectAuxSlot SelectExternal.
From Backend Require SelectAccessOrigin SelectAccessItems SelectPollFrame SelectPollLayout
  SelectObligations SelectLoadItems Amd64AuditCompiler Amd64StaticUsesMappedKind Encode
  Amd64PointerCasReached Amd64AllocatedOffsets Amd64EmitPools Amd64FlightSeparate
  Amd64FullCheck SelectOperands LocatedSlots SelectHomes SelectInstall SelectRep SelectLet.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** Sharing a [[lower]] changes which root a temporary uses. Neither
    the original aliases nor the new ones name the scratch slot. *)
Lemma aliases sy f pl : lower_function sy f = Some pl ->
  forall a b, In (a,b) (fr_aliases (pl_frame (entry_plan f pl))) -> a <> KAux /\ b <> KAux.
Proof.
  intro Low. assert (Safe : forall a b, In (a,b) (fr_aliases (pl_frame pl)) -> a <> KAux /\ b <> KAux).
  { unfold lower_function in Low. destruct (fused_blocks _ _); [|discriminate].
    destruct (signature _ _); [|discriminate]. destruct (return_protocol _); [|discriminate].
    destruct (Abi.frame_of _ _ _ _) as [[[fr payload] locals]|] eqn:Frame; [|discriminate].
    destruct (all_some _ _); [|discriminate]. destruct (public_object _); [|discriminate]. injection Low as <-.
    unfold Abi.frame_of in Frame. destruct (temp_storage _ _ _ _) as [[[keys roots] als]|] eqn:Storage in Frame;
      [|discriminate]. injection Frame as <- <- <-. cbn [pl_frame fr_aliases].
    unfold temp_storage in Storage. destruct (setjmp_sites _) eqn:Sites in Storage.
    - destruct (temp_slots _ _ _) in Storage; [|discriminate]. injection Storage as <- <- <-.
      intros a b I. apply in_flat_map in I as [[n [pool idx]] [_ Pair]].
      destruct pool; cbn [fst snd In] in Pair; intuition congruence.
    - destruct (_ || _) in Storage; [discriminate|]. injection Storage as <- <- <-. intros a b []. }
  unfold entry_plan,share_param_lowers. destruct (shared_flights f) as [|fp fps]; [exact Safe|].
  intros x y Mapped. apply in_map_iff in Mapped as [[src dst] [Update Member]].
  pose proof (Safe _ _ Member) as Old. destruct src; try (injection Update as <- <-; exact Old).
  destruct src; try (injection Update as <- <-; exact Old). cbn [fst] in Update.
  destruct (find _ _) as [[d q]|] in Update; [|injection Update as <- <-; exact Old].
  destruct (alias_of _ _) as [k|] eqn:Target in Update; [|injection Update as <- <-; exact Old].
  destruct (Nat.eqb _ _) in Update; [|injection Update as <- <-; exact Old].
  injection Update as <- <-. split; [discriminate|].
  unfold alias_of in Target. destruct (find _ _) as [[a b]|] eqn:Search in Target; [|discriminate].
  injection Target as <-. apply find_some in Search as [At _]. exact (proj2 (Safe _ _ At)).
Qed.

Lemma survives sy f pl rc : allocated_context sy f pl = Some rc -> reads_survive rc (allocated_blocks pl).
Proof.
  pose proof (function_numbered f) as Numbered. unfold allocated_context.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count]. destruct Numbered as (_ & _ & _ & Lookup).
  destruct (function_registers _ _ _ _ _) as [rm|] eqn:Allocated; [|discriminate]. intro Eq. injection Eq as <-.
  exact (Amd64Survives.numbered_reads_survive _ _ _ _ _ _ _ _ (Lookup rm) (build_rctx_regs _ _ _ _)
    (function_registers_valid _ _ _ _ _ _ Allocated)).
Qed.

Section File.
Context (md : Syntax.module) (x : plan_item).
Let sy := module_symbols md.
Let f := fn x.
Let pl := lowered x.
Let rc := context x.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some pl.
Hypothesis C : allocated_context sy f pl = Some rc.
Hypothesis Frame : frame_encodable (rc_cx rc).

Lemma exclusive d : slot (rc_cx rc) KAux = Some d -> forall k, slot (rc_cx rc) k = Some d -> k = KAux.
Proof.
  intros Aux k At. pose proof (LocatedSlots.slot_context _ _ _ _ C) as Choice.
  unfold context_selection in Choice. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Choice as (rm & _ & Eq). rewrite Eq in Aux,At.
  pose proof (aliases _ _ _ Low) as Safe.
  destruct (Amd64AllocatedOffsets.allocated_offset_source _ (rev' ns) cm rm _ _ _
    (Amd64EmitPools.entry_locals _ _ _ _ V M Low) At Aux) as (src & [Direct|Alias] & [Key|Other]).
  - congruence.
  - contradiction (proj1 (Safe _ _ Other) eq_refl).
  - contradiction (proj2 (Safe _ _ Alias) (eq_sym Key)).
  - contradiction (proj1 (Safe _ _ Other) eq_refl).
Qed.

Lemma scratch : exists d, slot (rc_cx rc) KAux = Some d /\ aux_slot rc (allocated_placement f pl rc) d = true.
Proof.
  destruct (Amd64PointerCasReached.selected_call_slots _ _ _ _ KAux Low (LocatedSlots.slot_context _ _ _ _ C)
    (or_intror (or_introl eq_refl))) as [d Aux]. exists d. split; [exact Aux|].
  pose proof (exclusive d Aux) as Only.
  destruct (SelectPollLayout.ready _ _ _ _ _ V M Low C) as [Bounds _ Slots Thread _ _ Saves Apart _ _].
  destruct (Slots _ _ Aux) as [Range Align].
  assert (Separate : forall j, frame_word (rc_cx rc) j -> d <> j -> SelectHomes.apart d j = true).
  { intros j [_ Mod] Ne. unfold SelectHomes.apart. rewrite orb_true_iff,!Z.leb_le.
    pose proof (Z.div_mod d 8 ltac:(lia)). pose proof (Z.div_mod j 8 ltac:(lia)). lia. }
  assert (Other : forall k j, k <> KAux -> slot (rc_cx rc) k = Some j -> SelectHomes.apart d j = true).
  { intros k j Ne At. apply Separate; [exact (Slots _ _ At)|]. intros ->. exact (Ne (Only _ At)). }
  unfold aux_slot,SelectHomes.spare. rewrite Thread,!andb_true_iff. repeat split.
  - unfold SelectInstall.slot_test,SelectRep.depth. rewrite !andb_true_iff,!Z.leb_le,Z.eqb_eq. lia.
  - rewrite fits_signed_iff. change (size_modulus S32 / 2) with 2147483648. unfold frame_encodable in Frame. lia.
  - exact (Other KThread _ ltac:(discriminate) Thread).
  - destruct (slot _ KRetbuf) eqn:Buf; [exact (Other KRetbuf _ ltac:(discriminate) Buf)|reflexivity].
  - apply forallb_forall. intros [r j] I. apply Separate; [exact (proj1 (Saves _ _ I))|].
    intros ->. exact (Apart _ _ I _ Aux).
  - apply orb_true_iff. right. unfold SelectHomes.apart. rewrite andb_true_iff,!orb_true_iff,!Z.leb_le. lia.
  - apply forallb_forall. intros [n k] _. cbn [fst snd]. apply andb_true_iff. split.
    + cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _); [|reflexivity].
      cbn [key_pm_loc]. destruct (nm_find _ _); [reflexivity|].
      destruct (slot (rc_cx rc) (KTmp n)) as [j|] eqn:At; [|reflexivity]. cbn [option_map SelectHomes.same_home].
      rewrite negb_true_iff,Z.eqb_neq. intros ->. discriminate (Only _ At).
    + destruct k; try reflexivity. cbn [allocated_placement pm_lower]. unfold lower_home.
      destruct (has_home _ _ _); [|reflexivity]. destruct (slot (rc_cx rc) (KLower (KTmp n))) as [j|] eqn:At; [|reflexivity].
      cbn [SelectHomes.same_home]. rewrite negb_true_iff,Z.eqb_neq. intros ->. discriminate (Only _ At).
Qed.

(** The same allocation check covers the destination and the value.
    It applies even when the store is the last use of a pointer. *)
Lemma saved eb idx op a n : In eb (allocated_blocks pl) ->
  In (EPlain idx (PInst (FFused op a))) (eb_insts eb) -> access_call a = RCallDuringReads ->
  In n (access_uses a) -> valid_use (temp_defs f) P (Tmp n) = true -> saved_source x n = true.
Proof.
  intros B I Call U Valid. pose proof (SelectAccessItems.argument _ _ _ (or_introl eq_refl) Valid) as Def.
  pose proof (SelectAccessItems.plain sy x Low _ _ _ _ _ _ B I U Def eq_refl) as Live.
  destruct (SelectAccessItems.address md sy x V M Low C n None Frame Def Live Logic.I)
    as (Base & _ & T & K & off & Slot).
  pose proof (survives _ _ _ _ C _ _ _ B I Call U) as Keep.
  unfold saved_source. cbn zeta. rewrite T,K,Slot. apply andb_true_iff in Base as [Base _]. fold rc in Base.
  unfold SelectLet.has_location in Base. fold rc. destruct (nm_find n (rc_reg rc)) eqn:Place; [exact (Keep _ Place)|exact Base].
Qed.

Lemma framed eb idx side p v atomic : In eb (allocated_blocks pl) ->
  In (EPlain idx (PInst (FFused (Amd64Access.aligned_check side 8 Write 8)
    (AStorePointer 0 v (AtValue (Tmp p)) (pointer_effects atomic))))) (eb_insts eb) ->
  SelectPollFrame.check (allocated_placement f pl rc) rc = true.
Proof.
  intros B I. apply (SelectPollLayout.structural _ _ _ _ _ V M Low C). split.
  - assert (Calls : forall ctx, lines_reach_safepoint (reblocks_lines_acc ctx (allocated_blocks pl) []) = true).
    { intro ctx. destruct (emitted_instruction ctx _ [] _ _ B I) as (pre & post & ->).
      unfold lines_reach_safepoint. rewrite !existsb_app. apply orb_true_iff. right. apply orb_true_iff. left.
      apply pointer_store_calls. destruct atomic; [right|left]; now left. }
    unfold allocated_context in C. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
    destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection C as Eq. rewrite <- Eq. apply Calls.
  - pose proof (base_bounds _ _ (SelectPollLayout.ready _ _ _ _ _ V M Low C)). unfold frame_encodable in Frame. lia.
Qed.

(** Validation requires an aligned write. The selector asks for
    exactly eight bytes even when a larger check would suffice. *)
Lemma protocol eb idx side r al off v p es : In eb (allocated_blocks pl) ->
  In (EPlain idx (PInst (FFused (Amd64Access.aligned_check side 8 r al)
    (AStorePointer off v (AtValue (Tmp p)) es)))) (eb_insts eb) ->
  r = Write /\ al = 8 /\ off = 0 /\ exists a, es = pointer_effects a /\
    clear_ok a x p = true /\ match v with Tmp n => saved_source x n = true | Const _ => True | Global _ => False end.
Proof.
  intros B I. destruct (SelectAccessOrigin.source _ _ _ _ _ _ V M Low B I)
    as (b & pre & xs & post & Block & Body & Pick & _).
  destruct (selected_check xs _ [] (Tmp p) side 8 r al (AStorePointer off v (AtValue (Tmp p)) es)
    Pick eq_refl ltac:(split; reflexivity)) as (q & old & raw & Eq & Ac & [_ Align] & Zero).
  change (off = 0) in Zero. subst off xs. pose proof (clear_source _ _ _ _ _ Ac) as R. subst raw.
  destruct (SelectAccessOrigin.coverage _ _ _ _ _ _ _ _ _ _ _ _ _ XPtr Write V M Block Body eq_refl)
    as (Use & _ & Permit & Div). change (al mod 8 = 0) in Div.
  assert (W : r = Write) by (destruct r; discriminate || reflexivity).
  assert (A : al = 8) by (destruct Align as [-> | [-> | [-> | ->]]]; discriminate || reflexivity).
  subst r al. repeat split.
  assert (Effects : exists a, es = pointer_effects a).
  { cbn [proven_access] in Ac. destruct (_ && _) eqn:Ok; [|discriminate].
    apply andb_true_iff in Ok as [_ Ok]. apply orb_true_iff in Ok as [H|H];
      apply Amd64StaticUsesMappedKind.effects_equal in H; [exists false|exists true]; exact H. }
  destruct Effects as [a ->]. exists a. split; [reflexivity|]. split.
  - assert (Kind : has_kind x 8 Write 8 = true).
    { rewrite allocated_blocks_map in B. apply in_map_iff in B as (pb & <- & PB).
      pose proof (proj1 (SelectOperands.block_bound p _ pb nm_empty) _ _ I) as PI.
      eapply SelectAccessItems.handler; [exact PB|exact PI|destruct side; reflexivity]. }
    pose proof (saved _ _ _ _ _ B I eq_refl (used (AStorePointer 0 v (AtValue (Tmp p)) (pointer_effects a)) p eq_refl) Use) as Dest.
    unfold clear_ok. cbn zeta. rewrite Dest,Kind. fold f pl rc. rewrite (framed _ _ _ _ _ _ B I).
    destruct a; [reflexivity|]. destruct scratch as (d & Slot & Good). rewrite Slot. exact Good.
  - assert (At : In (RawStorePointer 0 v (Tmp q) (pointer_effects a)) (b_insts b)).
    { apply Amd64FullCheck.prepared_member; [rewrite Body; apply in_or_app; right; right; now left|discriminate]. }
    pose proof (validated_inst _ _ _ _ V M Block At) as Valid.
    cbn [valid_inst] in Valid. apply andb_true_iff in Valid as [[_ H]%andb_true_iff _].
    destruct v; [eapply saved; [exact B|exact I|reflexivity|now left|exact H]|exact Logic.I|discriminate].
Qed.
End File.

(** Both store protocols can call the runtime. A preceding [[flight]]
    therefore keeps its own instruction, whatever its donor. *)
Lemma separate pl eb i j d op args lower kind off v dst es : In eb (allocated_blocks pl) ->
  ~ In (EFlightFused i j d op args lower kind (AStorePointer off v dst es)) (eb_insts eb).
Proof.
  rewrite allocated_blocks_map. intros B I. apply in_map_iff in B as (pb & <- & _).
  pose proof (Amd64FlightSeparate.fused_flight_noncalling _ _ _ _ _ _ _ _ _ _ I). discriminate.
Qed.

Lemma outside ls : forallb no_local ls = true -> forallb external_line ls = true.
Proof.
  intro No. apply forallb_forall. intros l Here. apply forallb_forall with (x:=l) in No; [|exact Here].
  unfold no_local,external_line,uninterrupted in *. destruct (fast_indirect l); [discriminate|].
  repeat match type of No with context [match ?v with _ => _ end] => destruct v; try discriminate end; reflexivity.
Qed.

Lemma quiet rc label idx side v p a : forallb external_line (reinst_lines rc label
  (EPlain idx (PInst (FFused (Amd64Access.aligned_check side 8 Write 8)
    (AStorePointer 0 v (AtValue (Tmp p)) (pointer_effects a)))))) = true.
Proof.
  assert (Lower : forall y r, forallb external_line (rlower_load rc y r) = true).
  { intros y r. destruct y; try reflexivity. unfold rlower_load,lower_load,slot_load,with_slot.
    destruct (slot _ _); reflexivity. }
  assert (Load : forall y r, forallb external_line (rload rc y L r) = true)
    by (intros; apply outside,SelectLoadItems.load).
  pose proof (outside _ (SelectLoadItems.local_check rc p p None side 8 Write 8 [] eq_refl)) as Prefix.
  unfold SelectAccessRun.checked_lines_from in Prefix. rewrite app_nil_r,!app_assoc in Prefix.
  destruct side; cbn [Amd64Access.aligned_check reinst_lines rpinst_lines access_place rraw_access];
    rewrite !app_assoc,forallb_app,andb_true_iff; split; try exact Prefix.
  all: destruct a; cbn [pointer_effects atomic_store_effects store_effects flat_map rpointer_store_effect rflight_load];
    try unfold rflight_load; rewrite !forallb_app,?Load,?Lower; unfold slot_load,slot_store,with_slot;
    repeat match goal with |- context [slot ?cx ?k] => destruct (slot cx k) end; reflexivity.
Qed.

(** The effect chooses the atomic family. Ordinary stores split on
    the source operand, and every constant counts as a clear. *)
Inductive family := Clear | VariableStore | Atomic.
Definition selected k := match k with
  | Clear => fam_clear | VariableStore => fam_variable | Atomic => fam_atomic_store end.
Definition ordinary k e := match e with
  | EPlain _ (PInst (FFused (HalfCheck _ 0 8 _ _ | Check 0 8 _ _)
      (AStorePointer _ v (AtValue (Tmp _)) es))) =>
      match es, k, v with
      | [AtomicWrite], Atomic, _ => true
      | [AtomicWrite], _, _ => false
      | _, Clear, Const _ | _, VariableStore, Tmp _ => true
      | _, _, _ => false end
  | _ => false end.
Definition residual k := SelectLoadItems.access_test (ordinary k).

Lemma direct_item md x n eb off idx side r al delta v p es k :
  valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function (module_symbols md) (fn x) = Some (lowered x) ->
  allocated_context (module_symbols md) (fn x) (lowered x) = Some (context x) ->
  frame_encodable (rc_cx (context x)) -> In eb (allocated_blocks (lowered x)) ->
  let e := EPlain idx (PInst (FFused (Amd64Access.aligned_check side 8 r al)
    (AStorePointer delta v (AtValue (Tmp p)) es))) in
  In e (eb_insts eb) -> action x = Instruction n eb off e ->
  (forall b, nth_error (fn_blocks (fn x)) n = Some b -> original_at true b eb off e =
    SelectLoadItems.guard_only e (firstn (source_count e)
      (skipn (preceding (firstn off (eb_insts eb))) (filter unlocated (b_insts b))))) ->
  selected k x = residual k x.
Proof.
  intros V M Low C Frame B e I Act Guard. unfold e in *.
  destruct (protocol md x V M Low C Frame eb idx side r al delta v p es B I)
    as (W & A & Z & a & E & Good & Saved). subst r al delta es.
  assert (Lines : forallb external_line (emitted x) = true) by (unfold emitted; rewrite Act; apply quiet).
  destruct k; unfold selected,fam_clear,fam_variable,fam_atomic_store,pointer_store_form,residual,SelectLoadItems.access_test;
    rewrite Act; destruct side,a,v; try contradiction;
    cbn [ordinary Amd64Access.aligned_check pointer_effects store_effects atomic_store_effects negb andb];
    rewrite ?Good,?Saved,?Lines; try reflexivity.
  all: destruct (nth_error _ _) as [blk|]; [|reflexivity];
    cbn [Amd64Access.aligned_check pointer_effects store_effects atomic_store_effects] in Guard;
    rewrite (Guard blk eq_refl),!andb_true_r; reflexivity.
Qed.

(** We read the guard in the source block because preparation can
    turn an unsupported guard into an ordinary check. *)
Theorem enumerated md os x k : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> frame_encodable (rc_cx (context x)) -> selected k x = residual k x.
Proof.
  intros V Built Member Frame.
  destruct (action x) as [| |n eb off e| |] eqn:Act;
    try solve [destruct k; unfold selected,fam_clear,fam_variable,fam_atomic_store,pointer_store_form,
      residual,SelectLoadItems.access_test; rewrite Act; reflexivity].
  apply (SelectObligations.enumerated Built) in Member as
    (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
  cbn [action] in Act. subst a.
  destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
  injection Eq as <- <- <- <-.
  assert (Guard : forall b, nth_error (fn_blocks f) n = Some b -> original_at true b eb off e =
    SelectLoadItems.guard_only e (firstn (source_count e)
      (skipn (preceding (firstn off (eb_insts eb))) (filter unlocated (b_insts b))))).
  { intros b Here. apply SelectLoadItems.only_guard. exact (SelectLoadItems.window _ _ _ _ _ _ _ _ Low Block Op Here). }
  enough (Case : (forall k, ordinary k e = false) /\
    (forall k, selected k (Item i f pl rc (Instruction n eb off e)) = false) \/
    exists idx side r al delta v p es, e = EPlain idx (PInst (FFused (Amd64Access.aligned_check side 8 r al)
      (AStorePointer delta v (AtValue (Tmp p)) es)))).
  { destruct Case as [[No Sel]|(idx & side & r & al & delta & v & p & es & ->)].
    - rewrite Sel. unfold residual,SelectLoadItems.access_test. cbn [action]. now rewrite No.
    - exact (direct_item md (Item i f pl rc (Instruction n eb off _)) n eb off idx side r al delta v p es k V (nth_error_In _ _ At) Low C Frame
        (nth_error_In _ _ Block) (nth_error_In _ _ Op) eq_refl Guard). }
  clear Guard Op.
  unfold ordinary.
  repeat first [solve [left; split; intros []; reflexivity] |
    solve [right; eexists; exists None; do 6 eexists; reflexivity] |
    solve [right; eexists; eexists (Some _); do 6 eexists; reflexivity] |
    match goal with |- (forall _, (match ?v with _ => _ end) = _) /\ _ \/ _ => destruct v end].
  all: left; split; [reflexivity|intro j]; destruct j; unfold selected,fam_clear,fam_variable,fam_atomic_store,pointer_store_form;
    cbn [action]; repeat match goal with |- (match ?v with _ => _ end) = false => destruct v end; reflexivity.
Qed.

Theorem encoded md os pad obj x k : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (Amd64AuditCompiler.output_lines os) = inl obj -> In x (items md) ->
  selected k x = residual k x.
Proof. intros V B E M. exact (enumerated _ _ _ _ V B M (SelectLoadItems.frame _ _ _ _ _ V B E M)). Qed.

From Nanofil Require Import IRNotation.

(** Each function must validate, encode and produce exactly one
    separate store. We record which families accept that store. *)
Definition observes f expected := let md := [IFunc f] in
  valid md = Some true /\
  match force_pieces (module_code_allocated md) with
  | Some os => match Encode.encode_lines false (Amd64AuditCompiler.output_lines os) with
    | inl _ => true | _ => false end | None => false end = true /\
  flat_map (fun x => match action x with
    | Instruction _ _ _ (EPlain _ (PInst (FFused _ (AStorePointer _ _ _ _)))) =>
        [filter (fun k => selected k x) [Clear;VariableStore;Atomic]]
    | _ => [] end) (items md) = [expected].

Definition plain p n v a := ir_fn{ "export" "plain"(P %"p", P %"v") -> (RClass P) {
  @"entry": (Let (TAtom "q") A (Check 0 n Write 8) [p]);
    (RawStorePointer 0 v (Tmp (TAtom "q")) (pointer_effects a)) => ret %"v"
} }.

Example direct_stores : let p := Tmp (TAtom "p") in let v := Tmp (TAtom "v") in
  observes (plain p 8 (Const 7) false) [Clear] /\
  observes (plain p 8 v false) [VariableStore] /\
  observes (plain p 8 p false) [VariableStore] /\
  observes (plain p 8 v true) [Atomic] /\
  observes (plain p 8 (Const 0) true) [Atomic] /\
  observes (plain p 16 v false) [] /\
  observes (plain (Const 0) 8 v true) [].
Proof. vm_compute. repeat split. Qed.

Definition indexed_store o a := ir_fn{ "export" "indexed"(P %"p", P %"v", L %"i") -> (RClass P) {
  @"entry": (Flight (TAtom "field") o [FAddress (Tmp (TAtom "p"));FValue (Tmp (TAtom "i"))]
      (LowerOf (Tmp (TAtom "v"))));
    %"q" : A = (Check 0 8 Write 8) %"field";
    (RawStorePointer 0 (Tmp (TAtom "v")) (Tmp (TAtom "q")) (pointer_effects a)) => ret %"v"
} }.

Example distinct_donors : observes (indexed_store Add false) [VariableStore] /\
  observes (indexed_store Sub true) [Atomic].
Proof. vm_compute. repeat split. Qed.

Example rewritten_guards :
  observes ir_fn{ "export" "conditional"(P %"p") -> (RClass P) {
    @"entry": %"g" : W = (SpanTest 0 8) %"p";
      %"q" : A = (RenewIf 0 8 Write 8) %"p", %"g";
      (RawStorePointer 0 (Const 0) (Tmp (TAtom "q")) store_effects) => ret %"p"
  } } [] /\
  observes ir_fn{ "export" "limited"(P %"p") -> (RClass P) {
    @"entry": %"u" : L = (Limit 8) %"p";
      %"q" : A = (CheckLimit 0 8 Write 8) %"p", %"u";
      (RawStorePointer 0 (Tmp (TAtom "p")) (Tmp (TAtom "q")) atomic_store_effects) => ret %"p"
  } } [].
Proof. vm_compute. repeat split. Qed.
