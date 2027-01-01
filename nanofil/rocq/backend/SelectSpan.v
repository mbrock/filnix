(** A [[span_test]] returns a word without trapping. We read both
    pointer words before writing the result, so either the address
    or the result can occupy a private slot. *)

From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Nanofil Require Validate IRNotation.
From Backend Require Import Text Asm Plan Layout EmitInst Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AuditDecode
  Amd64AuditEffect Amd64File Amd64Labels Amd64AllocatedHome Amd64StaticUsesLines Amd64Compiled
  Amd64AuditCompiler Amd64NativeHeap Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectFragment SelectALU SelectSpanBounds SelectSpanRun SelectFootprint SelectRetained SelectScalar
  SelectLayout SelectDriver SelectInv SelectLet SelectRouting SelectCompare SelectMoves SelectSpill SelectLoadForm SelectLoad.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectAccessSetup SelectAccessRun SelectSpanBranch SelectSpanGuard.

Definition span_input item rc p := match p with
  | Const _ => true
  | Tmp n => temp item n P && kept item n && has_location rc n &&
      match slot (rc_cx rc) (KLower (KTmp n)) with Some _ => true | None => false end
  | Global _ => false end.

Definition span_ok item rc d k o args := match k,o,args with
  | W,SpanTest _ _,[p] => has_location rc d && span_input item rc p
  | _,_,_ => false end.
Definition fam_span x := let_family (span_ok x) x.

Lemma span_shape item rc d k o args : span_ok item rc d k o args = true ->
  exists low high p, k = W /\ o = SpanTest low high /\ args = [p] /\
    has_location rc d = true /\ span_input item rc p = true.
Proof.
  unfold span_ok. destruct k,o; try discriminate. destruct args as [|p [|]]; try discriminate.
  rewrite andb_true_iff. intros [D I]. do 3 eexists. repeat split; eassumption.
Qed.

Lemma span_plain os md x ord eb off idx d low high p :
  action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d W (SpanTest low high) [p])))) ->
  resumes os md x = [].
Proof.
  intro Act. apply no_resumes. unfold emitted. rewrite Act.
  change (Forall (fun line => uninterrupted (outside_code (output_lines os)) line = true)
    (rspan_test_lines (context x) (eb_label eb) (decimal idx) low high p d)).
  rewrite span_lines. unfold span_code. rewrite !Forall_app. repeat split.
  - destruct p; cbn [rload class_half]; unfold with_slot,load_const_reg; cbn zeta;
      repeat match goal with
      | |- context [if ?t then _ else _] => destruct t
      | |- context [match ?t with Some _ => _ | None => _ end] => destruct t end; repeat constructor.
  - destruct p; unfold rlower_load,lower_load,slot_load,with_slot; try destruct (slot _ _); repeat constructor.
  - unfold span_paths,span_tests,span_end. repeat match goal with |- context [if ?t then _ else _] => destruct t end; repeat constructor.
  - unfold rstore_key,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
Qed.

(** A literal has no capability. Its zero [[lower]] takes the failure
    branch before the processor reads a header. A temporary supplies
    its lower from the frame even when its address also spills. *)
Lemma span_execute {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract}
  w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) cut post
  public inner c entry x b idx st locals cs locs rest j m fuel d low high p pc u :
  let f := fn x in let rc := context x in let pm := lo_place (layout_of md) f in
  let i := Let d W (SpanTest low high) [p] in
  let cur := cursor f st locals cs b (i::locs ++ rest) j m fuel in
  let lines := span_code rc b idx low high p d in let last := (pc + List.length lines)%nat in
  let run := run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge (layout_of md) cut post c in
  SelectRuntime.honest w rt -> unique_labels (output_lines os) = true ->
  prepared_insts locs = [] -> Abi.lower_function (Abi.module_symbols md) f = Some (lowered x) ->
  allocated_context (Abi.module_symbols md) f (lowered x) = Some rc ->
  In (d,W) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = W) ->
  span_input x rc p = true -> integer_destination pm rc inner entry m u d ->
  located_operands (layout_of md) cur -> active_frame w md os a inner entry cur u -> within c entry ->
  resident w md public cur u ->
  (forall K ro arrays, retained_on w md public cur u K ro arrays -> retained_on w md c cur u K ro arrays) ->
  placed_at (output_lines os) pc lines -> (forall t, (pc < t < last)%nat -> cut t = false) ->
  (forall next v, lreachable ge (layout_of md) cur next -> after_let f locals cs b rest j m fuel None next ->
    active md entry next v -> private_step ge (layout_of md) entry cur u next v -> run (cut last) next last v) ->
  run false cur pc u.
Proof.
  intros f rc pm i cur lines last run Honest Labels Skip Plan Ctx Member Unique Input Home Typed State Bounds
    (K & ro & arrays & Heap & _ & [Roots _] & _) Transfer Here Interior Done.
  pose proof (here _ _ _ _ _ _ _ _ State) as Rep.
  assert (Pm : pm = allocated_placement f (lowered x) rc).
  { unfold pm,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Body : body pm rc entry st u).
  { destruct Rep as (pl & rc' & P' & C' & Body). cbn [cur cursor lc_frame lf_fn lf_store] in P',C',Body.
    rewrite Plan in P'. injection P' as <-. rewrite Ctx in C'. now injection C' as <-. }
  assert (Setup : exists addr lw cap, let v := set_reg S64 RAX addr u in
    moves a c (layout_of md) cur u (rload rc p L "a") v /\
    moves a c (layout_of md) cur v (rlower_load rc p "rcx") (set_reg S64 RCX lw v) /\
    wrap S64 addr = addr /\ wrap S64 lw = lw /\ lower_on K m ro u lw cap /\ linked_lower rt ro lw cap /\
    SelectTerms.guard_operand (layout_of md) cur lw cap /\
    value_x ge (view pm st) P p = Some (WPtr (mkPtr addr cap))).
  { destruct p as [n|z|g]; [| |discriminate].
    - cbn [span_input] in Input. rewrite !andb_true_iff in Input.
      destruct Input as (((PI & PH) & Loc) & S). destruct (slot _ _) as [off|] eqn:Slot; try discriminate.
      assert (Ptr : In (n,P) (pm_temps pm)) by (rewrite Pm; exact (temp_member _ _ _ PI)).
      assert (LP : pm_lower pm n = HSlot off).
      { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,key_pm_loc,kept in *.
        unfold f. now rewrite PH,Slot. }
      assert (Slots : forall e, occupies pm n P (HSlot e) -> slot_ok rc entry u e).
      { intros e Occ. eapply (slots _ _ _ _ _ _ _ _ State _ _ n P e Plan Ctx);
          cbn [cur cursor lc_frame lf_fn]; rewrite <- Pm; assumption. }
      destruct (read_base a c (layout_of md) x pm entry st u n off None 0 Pm PH
        (proj2 (andb_true_iff _ _) (conj Loc eq_refl)) Ptr LP Body (Typed n P (or_introl eq_refl) Ptr)
        eq_refl Bounds (fun e H => Slots e (or_introl (eq_sym H)))) as (addr & cap & Lookup & _ & Bits & Fits & Load).
      specialize (Load cur). cbn [address_run SelectAccessStep.index_base] in Load. rewrite Fits in Load.
      apply (proj1 (in_body w md public cur u K ro ltac:(discriminate))) in Roots.
      assert (T : In (n,P) (function_temps f)) by (unfold pm,layout_of in Ptr; now rewrite LocatedNeed.allocated_inventory in Ptr).
      destruct (named_operand _ _ _ _ _ _ _ _ _ _ _ Honest Roots T (or_introl eq_refl) Bits LP) as [Root Link].
      assert (Access : slot_access rc c entry m u off S64 Read).
      { apply slot_accessible; [exact Bounds|apply Slots; now right|exact (proj1 (body_frame _ _ _ _ _ Body))]. }
      exists addr,(read_at S64 (bytes u) (get_reg S64 RBP u-off)),cap. split; [exact Load|]. split.
      + exact (lower_move a c (layout_of md) cur entry rc n off (set_reg S64 RAX addr u) Slot
          (slot_access_after _ _ _ _ _ (set_reg S64 RAX addr u) _ _ _ Access eq_refl eq_refl eq_refl)).
      + split; [unfold raw_address in Fits; rewrite Z.add_0_r in Fits; exact Fits|].
        split; [apply wrap_small,read_at_range|]. split; [exact Root|]. split; [exact Link|]. split.
        * intros _. exists n,addr. split; [reflexivity|exact Lookup].
        * cbn [value_x]. now rewrite Lookup.
    - exists (wrap S64 z),0,CNone. split.
      + exact (constant a c (layout_of md) cur u z false "rax" "eax" RAX eq_refl eq_refl).
      + split; [exact (immediate a c (layout_of md) cur _ "mov" "q" "rcx" false 0 RCX (or_introl eq_refl) eq_refl)|].
        split; [apply wrap_wrap|]. split; [reflexivity|]. split; [left; left; split; [constructor|now left]|].
        split; [apply original_lower with (m:=m); constructor|]. split; [|reflexivity].
        intros [(k & id & Bad & _)|Bad]; discriminate. }
  destruct Setup as (addr & lw & cap & Load & Lower & X & Word & Root & Link & Guard & InputValue).
  refine (span_run a c ge (layout_of md) cur route cut post w md K ro arrays rc b idx low high p d addr lw cap pc u
    Load Lower X Word Labels Here Interior (Transfer _ _ _ Heap) Root Link Guard _).
  set (bit := probe u lw addr low high). intros v [Same Value] Small.
  assert (Eval : inst_step ge (frame_of (layout_of md) (lc_frame cur)) m i =
    Some (IContinue (put d (WInt bit) (view pm st)) locals m)).
  { pose proof (proj2 (probe_agrees _ _ _ _ _ _ _ addr low high (retained_heap _ _ _ _ _ _ _ _ Heap) Root)) as Result.
    change (op_res (SpanTest low high) W [WPtr (mkPtr addr cap)] m = Some (OpRes (RVal (WInt bit)) m)) in Result.
    unfold pm in *. cbn -[value_x view lo_place op_res]. rewrite InputValue. cbn -[op_res]. now rewrite Result. }
  unfold integer_destination in Home. destruct (nm_find d _) as [dst|] eqn:Dst.
  - destruct Home as [Place Saved].
    destruct (write_result md entry ge f (lowered x) rc st locals cs b locs rest j m fuel d W (SpanTest low high) [p] u v dst bit
      Skip Plan Ctx (or_introl eq_refl) Member Unique Place Saved Rep (proj1 Same) (proj1 (proj2 Same))
      (fun s => preserve_body _ _ s _ _ _ Same) Small Eval) as (next & Reach & [After Active] & Effect).
    eexists _,next. split; [exact (result_move a c (layout_of md) cur _ _ _ _ _ Dst Value Small)|].
    split; [exact Reach|now apply Done].
  - destruct Home as (off & Slot & Place & Access).
    assert (Loan : slot_access rc c entry m u off S64 Write).
    { apply slot_accessible; [exact Bounds|exact (proj2 (proj1 Access))|exact (proj1 (body_frame _ _ _ _ _ Body))]. }
    destruct (write_slot_result md c entry ge f (lowered x) rc st locals cs b locs rest j m fuel d W (SpanTest low high) [p] u v off bit
      Skip Plan Ctx (or_introl (or_introl eq_refl)) Member Unique Place Loan Rep (proj1 Same) (proj1 (proj2 Same))
      (fun s => preserve_body _ _ s _ _ _ Same) Small Eval) as (next & Reach & [After Active] & Effect).
    assert (BP : get_reg S64 RBP v = get_reg S64 RBP u) by (apply (proj2 (proj2 Same)); [now left|discriminate]).
    pose proof (store_result a c (layout_of md) cur rc entry off v
      (slot_access_after _ _ _ _ _ v _ _ _ Loan (proj1 Same) (proj1 (proj2 Same)) BP)) as Store.
    rewrite BP,Value in Store. unfold rstore_key,slot_store,with_slot. rewrite Dst,Slot.
    eexists _,next. split; [exact Store|]. split; [exact Reach|now apply Done].
Qed.

Section CallerMode.
Context {allow_locals : bool}.

Theorem run_span_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  SelectRuntime.honest w rt ->
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  preserving_by w md os a ge allow_locals route (result:=result) fam_span.
Proof.
  intros Honest Valid Plain Keep Built Labels Typed x c l pc u Ok Site Cut _ Inv.
  assert (Sites : let_sites_by (allow_locals:=allow_locals) w md os a ge route (span_ok x) (fun _ _ _ _ _ => False)).
  { apply (home_sites_by _ _ _ _ _ route _ _ Valid Plain Keep Built Typed).
    intros y ord eb off idx d k o args Act Test.
    destruct (span_shape _ _ _ _ _ _ Test) as (low & high & p & -> & -> & -> & _).
    split; [exact (or_introl (or_introl eq_refl))|]. split; [intros; contradiction|].
    eapply span_plain; exact Act. }
  unfold fam_span,let_family in Ok. destruct (action x) as [| |ord eb offset ei| |] eqn:Act; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  destruct (span_shape _ _ _ _ _ _ Ok) as (low & high & p & -> & -> & -> & Dest & Input).
  destruct (Sites x c l pc u _ _ _ _ _ _ _ _ Act Ok Site Cut Inv) as
    (entry & st & locals & cs & locs & rest & j & m & fuel & -> & Skip & State & Plan & Ctx & Member & Unique & Home & _ & Pos & Interior & Exit).
  destruct Site as (X & _ & Listing & _). pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Here.
  destruct Inv as [Ready Outside Origin Path Replay Map _ Roots Program Local Bank].
  set (f := fn x) in *. set (rc := context x) in *. set (b := eb_label eb) in *.
  set (i := Let d W (SpanTest low high) [p]) in *.
  set (cur := cursor f st locals cs b (i::locs ++ rest) j m fuel) in *.
  pose proof (here _ _ _ _ _ _ _ _ State) as Rep. pose proof (bounds_at _ _ _ _ _ _ _ _ State) as Bounds.
  assert (Lines : emitted x = span_code rc b (decimal idx) low high p d).
  { unfold emitted. rewrite Act. apply span_lines. }
  rewrite Lines in Here,Interior,Exit.
  refine (span_execute w md os a ge route (cuts os md) (region_post m (rep os md (inv_by w md os a ge allow_locals route))) c c c
    entry x b (decimal idx) st locals cs locs rest j m fuel d low high p pc u Honest Labels Skip Plan Ctx Member Unique
    Input (Home Dest) (Typed _ _ Ready Path) State Bounds Roots (fun _ _ _ H => H) Here Interior _).
  intros next v Reach Next Active (Effect & results & Steps & Preserved & Flow).
  destruct (Exit None next _ Reach Next eq_refl) as [[Cut' Begin] [Site' Frame]].
  fold rc. rewrite Cut'. apply local_leaf. split; [now rewrite (proj1 Effect)|]. split; [exact Site'|]. constructor; try assumption.
  - destruct Path as (ticks & init & first & Neg & Start & Path). exists ticks,init,first.
    split; [exact Neg|]. split; [exact Start|eapply SelectLiveness.append_core; eassumption].
  - exact (replay_local _ _ _ _ _ _ _ Program Ready Replay Steps).
  - unfold backed. rewrite (proj1 (proj2 (proj2 (proj2 Effect)))). exact Map.
  - apply running; [exact Frame|exists entry; eapply keep_frame; eassumption|exact Begin].
  - eapply private_roots; [exact Ready|exact State|exact Active|exact Roots|exact Effect|exact (proj1 Preserved)|discriminate|exact (fun b => proj2 (proj2 (proj2 Frame)) b None)|exact (SelectRuntime.linked_origins _ _ Honest)|exact Program|exact Path|exact Local|exact (proj2 (proj2 Preserved))| |].
    { intros K0 ro0 pl0 rc0 f0 Lower0 Ctx0 Meta BP0 [Live0 _]. rewrite BP0 in Live0.
      eapply SelectMapFlow.flow_row; eassumption. }
    intros K' ro' Meta Old. destruct Program as (_ & _ & _ & Env).
    eapply local_demands; [exact Valid|exact Plain|exact Keep|exact Env|exact Ready|exact Path|exact Steps|exact Flow|
      exact Rep|exact Active|exact Meta|exact (proj1 Effect)|exact Old].
  - eapply keep_locals; [exact State|exact Active|exact Local|discriminate|exact (fun b => proj2 (proj2 (proj2 Frame)) b None)|exact Effect|exact Preserved].
  - unfold balance in *. now rewrite (proj1 Preserved),(proj1 Effect),(proj1 (proj2 Effect)).
Qed.

Theorem run_span {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :
  SelectRuntime.honest w rt ->
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  preserving w md os a ge allow_locals hs (result:=result) fam_span.
Proof. exact (run_span_by w md os a ge (FileRun a hs)). Qed.

Import IRNotation.
Example wide_span : let file := [IFunc ir_fn{ "export" "span"(P %"p") -> (RClass W) {
  @"entry": %"ok" : W = (SpanTest 4294967288 4294967296) %"p" => ret %"ok"
} }] in Validate.valid file = Some true /\
  match force_pieces (module_code_allocated file) with Some _ => True | None => False end /\
  existsb fam_span (items file) = true.
Proof. vm_compute. repeat split. Qed.
End CallerMode.
