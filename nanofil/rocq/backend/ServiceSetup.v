(** The generic branch reloads the checked function pointer and writes
    the arguments before the helper runs. The caller can identify the
    selected entry without knowing whether the helper returns. *)
From Stdlib Require Import String List ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps Walk Single ExternalMachine Identity.
From Backend Require Import Asm Text Plan Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64Labels Amd64StaticUsesLines Amd64ProcedureLoop Amd64LoopGuard
  Located LocatedAllocation LocatedLive LocatedNeed Gimso SelectTerms SelectRep SelectFile SelectStack SelectCall
  SelectDriver SelectRuntime SelectInv SelectRetained SelectImport SelectImportLane SelectRouting EmitInst SelectReturn ServiceRequest.
From Backend Require SelectMoves SelectFamilies SelectRoutes SelectWindows SelectDynamicForm SelectDynamicWindow
  SelectGenericSetup SelectGenericSend SelectAdapterCall OpaqueSite OpaqueRoute SelectMixed SelectIndirectRun
  SelectIndirectWords LocatedTyped SelectGenericCaller SelectAuxSlot SelectPacket SelectFootprint
  SelectCrossEdge OpaqueLoader SelectSpill ImageLibraryLines.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma inputs w md os {rt} (a : addresses rt (output_lines os)) ge c l q parent before
    x ord eb off op idx dst p sig size cells need results first :
  let rc := context x in let ir := config_of (layout_of md) l in
  let R := fun lw cap => forall K ro, active_demands w md c l before K ro -> home_lower w K (lc_mem l) ro before lw cap in
  LocatedTyped.located_operands (layout_of md) l -> active_frame w md os a c parent l before ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> lf_fn (lc_frame l) = fn x -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,args q,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true -> dest q = binding_of rc dst ->
  placed_at (output_lines os) (start os x) (emitted x) ->
  label_pc (output_lines os) (local_label (rc_cx rc) (eb_label eb) (decimal idx) "generic") = Some first ->
  at_lower ge ir q -> evaluated ge ir q ->
  OpaqueSite.early (layout_of md) l ir /\ Abi.call_signature (dest q) (args q) = Some sig /\
  rc_framed rc = true /\ (length (args q) <= 32)%nat /\
  placed_at (output_lines os) first (SelectGenericSetup.setup rc (args q) ++ [SelectAdapterCall.generic_line]) /\
  (forall j, (first < j <= first + length (SelectGenericSetup.setup rc (args q)))%nat -> cuts os md j = false) /\
  exists aux zs, slot (rc_cx rc) KAux = Some aux /\ 8 <= aux <= depth rc /\
    SelectPacket.packed rc parent before (fr_env (c_frame ir)) R (buffer_args (args q)) (actual q) zs.
Proof.
  intros rc ir R Typed State Built Unique X Fn Act Dec Ok Res Placed Label Lower Args.
  unfold SelectFamilies.fam_dynamic_for,SelectDynamicForm.admits in Ok. rewrite Act,Dec in Ok.
  destruct (nth_error _ _); [|discriminate]. apply andb_true_iff in Ok as [_ Ok].
  destruct (slot _ _) as [aux|] eqn:Slot; [|discriminate]. destruct (Abi.call_signature _ _) as [actual'|] eqn:Sig; [|discriminate].
  rewrite !andb_true_iff,!Z.eqb_eq in Ok.
  destruct Ok as [[[[[[[[[[[[[[Framed Depth] Dest] Input] Pointer] Aux] Source] Eq] Low] High] Dispatch] Emitted] Free] Single] Paths].
  subst actual'. destruct (SelectMemoryALU.same_lines _ _) as [Slow|]; [|discriminate].
  destruct (SelectDynamicWindow.slow_window os md x _ _ (eb_label eb) idx (args q) dst Built Unique X Slow Free Placed)
    as (Generic & Setup & Tail & Bound & End & Open).
  unfold rc in Label. rewrite Label in Generic. injection Generic as Eq. subst first.
  unfold SelectFamilies.dynamic_packet in Input. rewrite !andb_true_iff,Nat.leb_le in Input.
  destruct Input as [[Len Input] _].
  split; [exists (lf_store (lc_frame l)); split; [apply loses_same|destruct l as [[]]; reflexivity]|].
  split; [now rewrite Res|]. split; [exact Framed|]. split; [exact Len|]. split; [exact Setup|].
  split.
  { intros j [Lo Hi]. apply Open. split; [now apply Nat.lt_le_incl|]. rewrite End.
    exact (Nat.lt_le_trans _ _ _ (proj2 (Nat.lt_succ_r _ _) Hi) (Nat.le_add_r _ _)). }
  destruct (SelectWindows.item_facts md x X) as (_ & _ & Plan & Ctx & _).
  rewrite <- Fn in Plan,Ctx.
  pose proof (proj1 (SelectAuxSlot.aux_slot_ok _ _ _ _ _ Aux (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx))) as ValidSlot.
  destruct ValidSlot as [Range _ _ _ _ _ _ _].
  assert (Kinds : SelectIndirectWords.supported (args q) /\ forallb (SelectFamilies.mixed_argument x) (args q) = true).
  { unfold SelectIndirectWords.supported. rewrite Forall_forall,forallb_forall. rewrite forallb_forall in Input.
    split; intros [k z] Hit; specialize (Input _ Hit); destruct k; try discriminate; simpl; auto. }
  destruct Kinds as [Supported Mixed].
  pose proof (SelectFamilies.free_slot w md os a x c parent l before) as FreeSlot.
  destruct l as [[g st locals doom pt] cs m fuel]. unfold ir in *.
  destruct Lower as (Doom & At & _).
  cbn [config_of frame_of c_frame fr_at fr_doomed lc_frame lf_at lf_doomed lf_fn] in Fn,Doom,At. subst g doom pt.
  pose proof (here _ _ _ _ _ _ _ _ State) as Active.
  assert (Packet : forall more, incl more (args q) -> forallb (SelectFamilies.mixed_argument x) more = true ->
    exists xs zs, SelectMixed.mixed rc parent before (view (lo_place (layout_of md) (fn x)) st) R more xs zs).
  { induction more as [|[k src] tail IH]; intros Sub Check; [do 2 eexists; constructor|].
    cbn [forallb] in Check. apply andb_true_iff in Check as [OkArg OkTail].
    destruct (IH ltac:(intros arg' InArg; apply Sub; now right) OkTail) as (ys & words & RestArgs).
    assert (Used : forall n, src = Tmp n -> In n (Validate.inst_uses (code q))).
    { intros n ->. right. apply in_flat_map. exists (Tmp n). split;
        [apply in_map_iff; exists (Arg k (Tmp n)); split; [reflexivity|apply Sub; now left]|now left]. }
    destruct (class_eqb k P) eqn:IsPtr.
    { apply Interval.class_eqb_true in IsPtr. subst k.
      destruct (SelectFamilies.pair_at w md false false x parent st locals cs (label q) (code q::rest q) (branch q) m fuel before src
        X OkArg Active Typed Used) as (addr & lw & cap & Pair & Value & Wide & Root).
      do 2 eexists. eapply SelectMixed.pointer; eassumption. }
    assert (Width : exists half, class_half k = Some half /\ SelectFamilies.integer_source x k src = true).
    { destruct k; try discriminate. all: eexists; split; [reflexivity|].
      all: try exact OkArg; apply orb_true_iff; now left. }
    destruct Width as (half & Width & Checked).
    assert (Read : exists z, SelectMoves.input_word half rc parent before (view (lo_place (layout_of md) (fn x)) st) src z).
    { destruct (class_eqb k W) eqn:Short.
      - apply Interval.class_eqb_true in Short. subst k. injection Width as <-.
        exact (SelectFamilies.integer_at md x parent st locals cs (label q) (code q::rest q) (branch q) m fuel before true src X Checked
          (fun n k off InT Where => FreeSlot n k off X State eq_refl InT (or_introl (eq_sym Where))) Used Active Typed).
      - unfold SelectFamilies.integer_source in Checked. rewrite Short,andb_false_l,orb_false_r in Checked.
        exact (SelectFamilies.scalar_at md x parent st locals cs (label q) (code q::rest q) (branch q) m fuel before half k src Width X Checked
          (fun n off _ InT Where => FreeSlot n k off X State eq_refl InT (or_introl (eq_sym Where))) Used Active Typed). }
    destruct Read as [z Word]. do 2 eexists. eapply SelectMixed.scalar; [exact Width|exact Word|exact RestArgs]. }
  destruct (Packet _ (incl_refl _) Mixed) as (ys & zs & Given).
  pose proof (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given) as Values.
  assert (Some ys = Some (actual q)) by exact (eq_trans (eq_sym Values) Args). injection H as ->.
  exists aux,zs. split; [reflexivity|]. split; [exact Range|]. now apply SelectIndirectRun.saved_packet.
Qed.

(** The comparison observed a mismatch in the caller. The loader's
    tag must agree with that observation, so the expected key comes
    from offset eight even when the fast slot is absent. *)
Definition selected {rt lines} (a : addresses rt lines) w q sig tag key :=
  forall u m, represents_memory w u m -> OpaqueRoute.tagged u (base q) tag /\
    OpaqueRoute.service a u (base q) tag sig key.

Lemma loaded {count} (files : Fin.t count -> SelectCrossEdge.file) locate i initial expected w ge ir q before m sig tag key :
  let a := SelectCrossEdge.addr (files i) in
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true ->
  expected (base q) 8 = Some key -> OpaqueSite.runtime a w initial -> outside_function w (base q) ->
  at_lower ge ir q -> Abi.call_signature (dest q) (args q) = Some sig ->
  represents_memory w before m -> OpaqueRoute.tagged before (base q) tag -> tag <> sig ->
  selected a w q sig tag key.
Proof.
  intros a Check Key Runtime Outside Lower Sig Memory [_ Read] Miss.
  destruct (OpaqueLoader.sound files locate i initial expected _ _ _ _ _ Check (registered_lower _ _ _ Lower) Sig)
    as (t & k & Tag & Want & Entry & _).
  pose proof (Runtime _ Outside before m Memory t sig k Tag Entry) as [[_ Same] _].
  assert (t = tag) as Eq by congruence. rewrite Eq in Want,Tag,Entry. unfold OpaqueRoute.offset in Want.
  apply Z.eqb_neq in Miss. rewrite Miss,Key in Want. injection Want as <-.
  intros u mem H. exact (Runtime _ Outside u mem H tag sig key Tag Entry).
Qed.

(** The same machine state can occur at two different instructions.
    We index the permission by the current line until the helper
    replies. The copy that follows has only ordinary permissions. *)
Definition permission := nat -> function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop.
Definition continuation := bool -> lconfig -> nat -> machine -> Prop.
Section Dispatch.
Context {rt lines} {a : addresses rt lines} (route : routing a) (OutsideStep : OpenIR.effect)
  (owned : permission) (result : FileCall.exit_contract) (ge : genv) (lo : layout) (cut : nat -> bool)
  (after : function_call -> lconfig -> nat -> machine -> Prop) (c : function_call).

Definition line_rule (run : continuation) := forall l pc u op suf args,
  nth_error lines pc = Some (Ins op suf args) -> stays route (Ins op suf args) u ->
  permitted (owned pc) a lo c l u (Ins op suf args) ->
  (forall h, match file_step a h pc (Ins op suf args) u with
    | Some (Go j,v) => exists m, lreachable ge lo l m /\ run (cut j) m j v
    | Some (Halt why,v) => finished result ge lo c l why v
    | None => False end) -> run false l pc u.

Definition dispatch stop l pc u := forall run : continuation, line_rule run ->
  (forall s z j v, run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut after c s z j v ->
    run s z j v) -> run stop l pc u.

Lemma line : line_rule dispatch.
Proof.
  intros l pc u op suf args At Stay Permit Steps run Line End.
  refine (Line _ _ _ _ _ _ At Stay Permit _). intro h. specialize (Steps h).
  destruct (file_step _ _ _ _ _) as [[[j|why] v]|]; try exact Steps.
  destruct Steps as (m & Move & Next). exists m. split; [exact Move|exact (Next run Line End)].
Qed.
End Dispatch.

Lemma follow {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect}
    (owned : permission)
    (More : forall j f m v p n r, FileCall.owned f m v p n r -> owned j f m v p n r)
    {rt lines} (a : addresses rt lines) (route:routing a) ge lo cut after c l first before body last post :
  let run := dispatch route OutsideStep owned result ge lo cut after c in
  stays_on route body -> placed_at lines first body -> (first + length body)%nat = last ->
  (forall j, (first < j <= last)%nat -> cut j = false) -> reaches route c first before ->
  SelectSpill.trace a c lo l body before post ->
  (forall u, reaches route c last u -> post u -> run false l last u) -> run false l first before.
Proof.
  intros run. revert first before. induction body as [|[| |op suf args|] tail IH];
    intros first before Stay Here Size Open Reach Trace Next; try contradiction.
  - rewrite Nat.add_0_r in Size. subst last. now apply Next.
  - destruct (SelectRoutes.placed_cons _ _ _ _ Here) as [At Rest]. destruct Trace as [(o & Decode & Access) Step].
    pose proof (Stay _ (or_introl eq_refl) before) as Local. cbn [length] in Size.
    unfold run. eapply line; [exact At|exact Local| |].
    + exists o. split; [exact Decode|]. intros p n r H. destruct (Access p n r H) as [Own|Other]; [left; now apply More|now right].
    + intro h. destruct (Step h first) as (v & Go & Trace). rewrite Go. exists l. split; [apply rt_refl|].
      rewrite Open by lia. apply (IH (S first) v); try assumption; try lia.
      * intros line Hit. apply Stay. now right.
      * intros j H. apply Open. lia.
      * exact (reach_step route c first before op suf args h _ _ Reach At Local Go).
Qed.

(** The continuation receives the packet at the call instruction for
    every execution of the setup. It still has to handle the call. *)
Theorem send {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect}
    (owned : permission)
    (More : forall j f m v p n r, FileCall.owned f m v p n r -> owned j f m v p n r)
    w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c l q parent before
    x ord eb off op idx dst p sig size cells need results first tag key after :
  let rc := context x in let ir := config_of (layout_of md) l in
  let pc := (first + length (SelectGenericSetup.setup rc (args q)))%nat in
  let R := fun lw cap => forall K ro, active_demands w md c l before K ro -> home_lower w K (lc_mem l) ro before lw cap in
  let run := dispatch route OutsideStep owned result ge (layout_of md) (cuts os md) after c false l in
  program_ok md ge -> ready w md c -> LocatedTyped.located_operands (layout_of md) l -> active_frame w md os a c parent l before ->
  lc_callers l = [] -> backed c before -> resident w md c l before -> reaches route c first before ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> lf_fn (lc_frame l) = fn x -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,args q,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true -> dest q = binding_of rc dst ->
  placed_at (output_lines os) (start os x) (emitted x) ->
  label_pc (output_lines os) (local_label (rc_cx rc) (eb_label eb) (decimal idx) "generic") = Some first ->
  at_lower ge ir q -> evaluated ge ir q ->
  (forall aux, slot (rc_cx rc) KAux = Some aux -> contents parent before aux = base q) ->
  SelectFootprint.function_header before (base q) -> tag <> sig ->
  (Abi.call_signature (dest q) (args q) = Some sig -> selected a w q sig tag key) ->
  (forall u, OpaqueSite.early (layout_of md) l ir ->
    SelectGenericSetup.prepared parent before u (base q) (args q) ->
    SelectGenericSend.packet_at c R u 0 (buffer_args (args q)) (actual q) ->
    reaches route c pc u -> nth_error (output_lines os) pc = Some SelectAdapterCall.generic_line ->
    16 <= base q < 2^48 -> OpaqueRoute.tagged u (base q) tag -> tag <> sig ->
    OpaqueRoute.service a u (base q) tag sig key -> Abi.call_signature (dest q) (args q) = Some sig ->
    sig <> Abi.never_signature -> 8 <= stack u <= stack (call_machine c) ->
    limit (call_machine c) - stack_slack <= stack u - 8 -> run pc u) -> run first before.
Proof.
  intros rc ir pc R run Program Ready Path State Empty Back Roots Reach Built Unique X Fn Act Dec Ok Res Placed Label Lower Args Word [Range _] Miss Link Next.
  destruct (inputs w md os a ge c l q parent before x ord eb off op idx dst p sig size cells need results first
    Path State Built Unique X Fn Act Dec Ok Res Placed Label Lower Args)
    as (Early & Sig & Framed & Len & Here & Inside & aux & zs & Slot & Bound & Packed).
  destruct (SelectWindows.item_facts md x X) as (_ & _ & Plan & Ctx & _). rewrite <- Fn in Plan,Ctx.
  assert (Small : wrap S64 (base q) = base q) by (apply wrap_small; change (0 <= base q < 2^64); lia).
  pose proof State as [(pl & ctx & P & C & Body) _ Area _ _ _ Cont _ _ _].
  rewrite Empty in Cont. change (parent = call_machine c) in Cont. subst parent.
  rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (exit_link _ _ _ Area Framed) as (_ & d & Thread & D).
  assert (N : length (buffer_args (args q)) = length (args q)) by apply length_map.
  pose proof (SelectGenericSetup.run_setup a c (layout_of md) l rc before d aux (base q) (fr_env (c_frame ir)) R
    (buffer_args (args q)) (actual q) zs c Area Frame Framed (conj (Z.le_refl _) eq_refl) eq_refl
    (initial_cc _ _ _ Ready) Back Thread D Slot Bound (Word _ Slot) Small Packed ltac:(lia)) as Send.
  unfold SelectGenericSetup.prepared in Send. rewrite SelectGenericCaller.same_setup,N in Send.
  destruct (SelectRoutes.placed_split _ _ _ _ Here) as [Start Call].
  destruct (SelectRoutes.placed_cons _ _ _ _ Call) as [Line _].
  refine (follow (result:=result) (OutsideStep:=OutsideStep) owned More a route ge (layout_of md) (cuts os md) after c l
    first before _ pc _ _ Start eq_refl Inside Reach Send _).
  - apply ImageLibraryLines.plain. unfold SelectGenericSetup.setup. rewrite !ImageLibraryLines.append. split.
    + clear -rc q. induction (Abi.generic_args (args q)) as [|[i k [v|j] low] cells IH]; [reflexivity| |].
      all: cbn [flat_map]; apply ImageLibraryLines.append; split; [|exact IH].
      * unfold rgeneric_call_arg. rewrite !ImageLibraryLines.append. split; [apply ImageLibraryLines.load_value|].
        split; [destruct low as [[p|p]|]; try reflexivity; unfold rlower_load,lower_load,slot_load,with_slot; destruct p; try reflexivity; destruct (slot _ _); reflexivity|].
        split; [unfold slot_load,with_slot; destruct (slot _ _); reflexivity|unfold cell_stores; destruct (i <? inline_cells); reflexivity].
      * reflexivity.
    + unfold slot_load,with_slot,rc. destruct (slot (rc_cx (context x)) KThread), (slot (rc_cx (context x)) KAux); repeat split.
  - intros u At [Prep Packet]. pose proof Prep as (Map & _ & _ & _ & Bytes & Regs).
    destruct Roots as (K & ro & arrays & Heap & _).
    assert (Memory : represents_memory w u (lc_mem l)).
    { refine (proj1 (private_stable _ _ _ Ready _ u _ (history_at _ _ _ _ _ _ _ _ Heap) _)).
      intros z Away. split; [apply Bytes; intro Hit; apply Away; right; now right|now rewrite Map]. }
    destruct (Link Sig u _ Memory) as [Tag Entry].
    pose proof (proj1 (OpaqueRoute.emitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Dec)) as Fast.
    assert (SP : stack u = stack before) by exact (Regs RSP (or_introl eq_refl)).
    apply (Next u Early Prep Packet At Line Range Tag Miss Entry Sig Fast);
      rewrite SP,(proj1 (proj2 Frame)); destruct Area; unfold stack_slack,at_slot in *; lia.
Qed.
