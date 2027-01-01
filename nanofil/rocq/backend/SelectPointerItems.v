(** A pointer load reads an address and its [[lower]]. Validation
    supplies the alignment, and allocation separates the two results.
    The selector still requires a read check covering exactly one word. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps EmitInst Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64Compiled Amd64AuditEffect
  Amd64Guarded Located LocatedAllocation SelectDriver SelectAccessSource SelectPointerForm
  SelectLoadForm SelectAccessStep SelectOffset SelectAccessInputs SelectLayout SelectWindows SelectExternal.
From Backend Require SelectAccessOrigin SelectAccessItems SelectGetterItems SelectAllocForm SelectPollFrame
  SelectPollLayout SelectObligations SelectLoadItems Amd64Frame Amd64EmitFrame Amd64AuditCompiler
  Amd64StaticUsesMappedKind Amd64FlightSeparate Encode.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The atomic helper is a call, so the emitter links the frame.
    A folded flight cannot contain that call. *)
Lemma atomic rc bs eb idx side p d : In eb bs ->
  In (EPlain idx (PInst (FFused (Amd64Access.aligned_check side 8 Read 8)
    (ALoadPointer d 0 [AtomicRead] (AtValue (Tmp p)))))) (eb_insts eb) ->
  lines_reach_safepoint (reblocks_lines_acc rc bs []) = true.
Proof.
  intros B I. destruct (emitted_instruction rc _ [] _ _ B I) as (pre & post & ->).
  unfold lines_reach_safepoint. rewrite !existsb_app. apply orb_true_iff. right. apply orb_true_iff. left.
  destruct side; cbn [Amd64Access.aligned_check reinst_lines rpinst_lines access_place rraw_access flat_map];
    rewrite !existsb_app; repeat rewrite orb_true_r; reflexivity.
Qed.

Section File.
Context (md : Syntax.module) (x : plan_item).
Let sy := module_symbols md.
Let f := fn x.
Let pl := lowered x.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some pl.
Hypothesis C : allocated_context sy f pl = Some (context x).
Hypothesis Frame : Amd64Frame.frame_encodable (rc_cx (context x)).

Lemma linked eb idx side p d : In eb (allocated_blocks pl) ->
  In (EPlain idx (PInst (FFused (Amd64Access.aligned_check side 8 Read 8)
    (ALoadPointer d 0 [AtomicRead] (AtValue (Tmp p)))))) (eb_insts eb) ->
  SelectPollFrame.check (allocated_placement f pl (context x)) (context x) = true.
Proof.
  intros B I. apply (SelectPollLayout.structural _ _ _ _ _ V M Low C). split.
  - unfold allocated_context in C. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
    destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection C as Eq. rewrite <- Eq.
    exact (atomic _ _ _ _ _ _ _ B I).
  - pose proof (Amd64EmitFrame.base_bounds _ _ (SelectPollLayout.ready _ _ _ _ _ V M Low C)).
    unfold Amd64Frame.frame_encodable in Frame. lia.
Qed.

(** The guard may authorize a wider range than the load needs.
    Its alignment must be a multiple of eight, and the emitter
    supports no alignment larger than eight. *)
Lemma protocol eb e p ptr delta side al d off es :
  In eb (allocated_blocks pl) -> In e (eb_insts eb) ->
  form p 8 Read al (ALoadPointer d off es (AtValue (Tmp ptr))) p ptr delta side e ->
  al = 8 /\ off = 0 /\ (es = load_effects \/ es = [AtomicRead]).
Proof.
  intros B I Shape. destruct (SelectAccessOrigin.source _ _ _ _ _ _ V M Low B I)
    as (b & pre & xs & post & Block & Body & Pick & _).
  destruct (selected_check xs e (prefix_from p p ptr delta) (Tmp ptr) side 8 Read al
    (ALoadPointer d off es (AtValue (Tmp ptr))) Pick eq_refl ltac:(inversion Shape; subst; repeat split))
    as (q & old & raw & Eq & Ac & [_ Align] & Zero).
  change (off = 0) in Zero. subst off xs. pose proof (pointer_source _ _ _ _ _ _ Ac) as R. subst raw.
  rewrite <- app_assoc,app_assoc with (l:=pre) in Body.
  destruct (SelectAccessOrigin.coverage _ _ _ _ _ _ _ _ _ _ _ _ _ XPtr Read V M Block Body eq_refl)
    as (_ & _ & _ & Div). change (al mod 8 = 0) in Div.
  split; [destruct Align as [-> | [-> | [-> | ->]]]; discriminate || reflexivity|]. split; [reflexivity|].
  cbn [proven_access] in Ac. destruct (_ && _) eqn:Ok; [|discriminate].
  apply andb_true_iff in Ok as [_ Ok]. apply orb_true_iff in Ok as [H|H];
    apply Amd64StaticUsesMappedKind.effects_equal in H; auto.
Qed.

Lemma complete eb e p ptr delta side al d off es :
  In eb (allocated_blocks pl) -> In e (eb_insts eb) ->
  form p 8 Read al (ALoadPointer d off es (AtValue (Tmp ptr))) p ptr delta side e ->
  (forall y, delta <> Some (Unchanged,y)) -> pointer_item x e = true.
Proof.
  intros B I Shape NotCopy. destruct (protocol _ _ _ _ _ _ _ _ _ _ B I Shape) as (-> & -> & Effects).
  destruct (transfer md sy x V M Low C Frame _ _ _ _ _ _ _ _ _ _ _
    (fun q => Let d P (RawLoadPointer 0 es) [Tmp q]) XPtr Read B I Shape eq_refl
    (fun q i => pointer_source i q _ _ _ _) (fun _ => eq_refl))
    as (((Base & Off & Temp & Kept & [slot Slot] & Link & Kind & Ptr) & _) & _ & _ & b & q & Block & At & _).
  assert (Def : In (d,P) (temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Block|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact At|now left]. }
  pose proof (SelectGetterItems.result md x eb e d V M Low C B I ltac:(destruct Shape; now left) Def) as Dest.
  assert (Ok : pointer_ok x p ptr delta d = true).
  { unfold pointer_ok,SelectAllocForm.result_ok in *. cbn zeta in Dest |- *. rewrite Base,Off,Slot.
    destruct (Layout.slot _ (KLower (KTmp d))); [|discriminate]. rewrite !andb_true_iff in Dest.
    destruct delta; [destruct Ptr as [-> ->]|rewrite (proj2 (name_eqb_true _ _) Ptr)];
      rewrite !andb_true_iff; intuition. }
  inversion Shape; subst.
  - destruct Effects as [-> | ->]; [destruct side; exact Ok|].
    pose proof (linked _ _ _ _ _ B I) as Safe. destruct side; apply andb_true_iff; now split.
  - assert (Ord : es = load_effects).
    { destruct Effects as [Normal | ->]; [assumption|]. rewrite allocated_blocks_map in B.
      apply in_map_iff in B as (pb & <- & _).
      pose proof (Amd64FlightSeparate.fused_flight_noncalling _ _ _ _ _ _ _ _ _ _ I). discriminate. }
    subst es. destruct t; [| |exfalso; exact (NotCopy y eq_refl)];
      cbn [pointer_item adjust_op index_args rights_write load_effects];
      rewrite !(proj2 (name_eqb_true _ _) eq_refl); exact Ok.
Qed.
End File.

(** A direct load can call the atomic helper. The only folded
    addresses this family accepts add or subtract an index from
    the same pointer that supplies the capability. *)
Definition ordinary e := match e with
  | EPlain _ (PInst (FFused (HalfCheck _ 0 8 Read _ | Check 0 8 Read _)
      (ALoadPointer _ _ _ (AtValue (Tmp _))))) => true
  | EFlightFused _ _ _ (Add | Sub) [FAddress (Tmp p); FValue _] (LowerOf (Tmp base))
      (mkKind 8 false _) (ALoadPointer _ _ _ _) => name_eqb p base
  | _ => false end.

Lemma necessary x e : pointer_item x e = true -> ordinary e = true.
Proof.
  unfold pointer_item. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: try reflexivity; rewrite !andb_true_iff; now intros [[Same _] _].
Qed.

Lemma sufficient md x eb e : valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function (module_symbols md) (fn x) = Some (lowered x) ->
  allocated_context (module_symbols md) (fn x) (lowered x) = Some (context x) ->
  Amd64Frame.frame_encodable (rc_cx (context x)) -> In eb (allocated_blocks (lowered x)) ->
  In e (eb_insts eb) -> ordinary e = true -> pointer_item x e = true.
Proof.
  intros V M Low C Frame B I. unfold ordinary.
  repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: intro Test; try (apply name_eqb_true in Test; subst;
    destruct (SelectAccessItems.folded _ _ _ _ _ _ _ _ _ _ B I) as (pb & _ & _ & _ & Place & _);
    cbn [access_place] in Place; subst).
  all: lazymatch type of I with
    | In (EPlain ?i (PInst (FFused (Check _ _ _ ?al) (ALoadPointer ?d ?off ?es (AtValue (Tmp ?p)))))) _ =>
        exact (complete md x V M Low C Frame _ _ _ _ _ _ _ _ _ _ B I
          (direct p 8 Read al (ALoadPointer d off es (AtValue (Tmp p))) i None) ltac:(discriminate))
    | In (EPlain ?i (PInst (FFused (HalfCheck ?bd _ _ _ ?al) (ALoadPointer ?d ?off ?es (AtValue (Tmp ?p)))))) _ =>
        exact (complete md x V M Low C Frame _ _ _ _ _ _ _ _ _ _ B I
          (direct p 8 Read al (ALoadPointer d off es (AtValue (Tmp p))) i (Some bd)) ltac:(discriminate))
    | In (EFlightFused ?i ?j ?ptr ?o [FAddress (Tmp ?p); FValue ?y] _ (mkKind _ _ ?al) ?a) _ =>
        let t := match o with Add => constr:(Increase) | Sub => constr:(Decrease) end in
        exact (complete md x V M Low C Frame _ _ _ _ _ _ _ _ _ _ B I
          (indexed p 8 Read al a i j ptr t y p ltac:(congruence)) ltac:(discriminate))
  end.
Qed.

Lemma quiet x e label : pointer_item x e = true ->
  forallb (uninterrupted runtime_name) (reinst_lines (context x) label e) = true.
Proof.
  intro Item. destruct (pointer_shape _ _ Item) as (p & ptr & delta & side & d & idx & es & _ & Effects & Lines & _).
  rewrite Lines. unfold SelectAccessRun.checked_lines. rewrite app_assoc,app_assoc,forallb_app,andb_true_iff. split.
  - pose proof (SelectLoadItems.local_check (context x) p p delta side 8 Read 8 [] eq_refl) as Prefix.
    unfold SelectAccessRun.checked_lines_from in Prefix. rewrite app_nil_r,!app_assoc in Prefix.
    apply forallb_forall. intros l Here. apply forallb_forall with (x:=l) in Prefix; [|exact Here].
    unfold no_local,uninterrupted in *. destruct (fast_indirect l); [discriminate|].
    repeat match type of Prefix with context [match ?v with _ => _ end] => destruct v; try discriminate end; reflexivity.
  - rewrite forallb_app,andb_true_iff. split; [destruct Effects as [-> | [-> _]]; reflexivity|].
    unfold rflight_store,rstore_key,slot_store,with_slot. cbn zeta.
    destruct (nm_find d _); repeat match goal with |- context [slot ?cx ?k] => destruct (slot cx k) end; reflexivity.
Qed.

(** Preparation rewrites several guards into the same check. We
    inspect the original guard, skipping the flight when present.
    The raw instruction cannot introduce another guard. *)
Definition residual := SelectLoadItems.access_test ordinary.

Theorem enumerated md os x : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> Amd64Frame.frame_encodable (rc_cx (context x)) ->
  (fam_pointer_load x = true <-> residual x = true).
Proof.
  intros V Built Member Frame. unfold fam_pointer_load,residual,SelectLoadItems.access_test.
  destruct (action x) as [| |n eb off e| |] eqn:Act; try reflexivity.
  destruct (nth_error _ _) as [b|] eqn:Here; [|now rewrite !andb_false_r].
  assert (Item : (ordinary e = true -> pointer_item x e = true) /\
      selected_chunk (map prepared_check (firstn (source_count e)
        (skipn (preceding (firstn off (eb_insts eb))) (filter unlocated (b_insts b))))) e).
  { apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-. split; [|exact (SelectLoadItems.window _ _ _ _ _ _ _ _ Low Block Op Here)].
    exact (sufficient md (Item i f pl rc (Instruction n eb off e)) eb e V (nth_error_In _ _ At) Low C Frame
      (nth_error_In _ _ Block) (nth_error_In _ _ Op)). }
  destruct Item as [Give Pick]. unfold original_at. rewrite (SelectLoadItems.only_guard _ _ Pick),!andb_true_iff. split.
  - intros [H [Orig _]]. split; [exact (necessary _ _ H)|exact Orig].
  - intros [H Orig]. specialize (Give H). repeat split; try assumption. unfold emitted. rewrite Act. now apply quiet.
Qed.

Theorem encoded md os pad obj x : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (Amd64AuditCompiler.output_lines os) = inl obj -> In x (items md) ->
  (fam_pointer_load x = true <-> residual x = true).
Proof. intros V B E M. exact (enumerated _ _ _ V B M (SelectLoadItems.frame _ _ _ _ _ V B E M)). Qed.

From Nanofil Require Import IRNotation.

(** Each example must produce one pointer load of the expected form.
    We test the item and the whole family separately because only
    the family looks at the source before preparation. *)
Definition observes f flight item family := let md := [IFunc f] in
  valid md = Some true /\
  match force_pieces (module_code_allocated md) with
  | Some os => match Encode.encode_lines false (Amd64AuditCompiler.output_lines os) with
    | inl _ => true | _ => false end | None => false end = true /\
  flat_map (fun x => match action x with
    | Instruction _ _ _ ((EPlain _ (PInst (FFused _ (ALoadPointer _ _ _ _)))) as e) =>
        [(false,pointer_item x e,fam_pointer_load x)]
    | Instruction _ _ _ ((EFlightFused _ _ _ _ _ _ _ (ALoadPointer _ _ _ _)) as e) =>
        [(true,pointer_item x e,fam_pointer_load x)]
    | _ => [] end) (items md) = [(flight,item,family)].

Definition plain v n r es := ir_fn{ "export" "plain"(P %"p") -> (RClass P) {
  @"entry": (Let (TAtom "q") A (Check 0 n r 8) [v]);
    %"d" : P = (RawLoadPointer 0 es) %"q" => ret %"d"
} }.

Example direct_loads : let p := Tmp (TAtom "p") in
  observes (plain p 8 Read load_effects) false true true /\
  observes (plain p 8 Read [AtomicRead]) false true true /\
  observes (plain p 16 Read load_effects) false false false /\
  observes (plain p 8 Write load_effects) false false false /\
  observes (plain (Const 0) 8 Read load_effects) false false false.
Proof. vm_compute. repeat split. Qed.

Definition folded o args lower := ir_fn{ "export" "folded"(P %"p", P %"other", L %"i") -> (RClass P) {
  @"entry": (Flight (TAtom "field") o args lower);
    %"q" : A = (Check 0 8 Read 8) %"field";
    %"d" : P = (RawLoadPointer 0 load_effects) %"q" => ret %"d"
} }.

Example indexed_loads : let p := Tmp (TAtom "p") in let i := Tmp (TAtom "i") in
  let args := [FAddress p;FValue i] in let other := LowerOf (Tmp (TAtom "other")) in
  observes (folded Add args (LowerOf p)) true true true /\
  observes (folded Sub args (LowerOf p)) true true true /\
  observes (folded Add args other) true false false /\
  observes (folded Sub args other) true false false /\
  observes (folded Copy [FValue i] (LowerOf p)) true false false /\
  observes (folded Add args LowerNone) true false false.
Proof. vm_compute. repeat split. Qed.

Example rewritten_guards :
  observes ir_fn{ "export" "conditional"(P %"p") -> (RClass P) {
    @"entry": %"g" : W = (SpanTest 0 8) %"p";
      %"q" : A = (RenewIf 0 8 Read 8) %"p", %"g";
      %"d" : P = (RawLoadPointer 0 load_effects) %"q" => ret %"d"
  } } false true false /\
  observes ir_fn{ "export" "limited"(P %"p") -> (RClass P) {
    @"entry": %"u" : L = (Limit 8) %"p";
      %"q" : A = (CheckLimit 0 8 Read 8) %"p", %"u";
      %"d" : P = (RawLoadPointer 0 load_effects) %"q" => ret %"d"
  } } false true false.
Proof. vm_compute. repeat split. Qed.
