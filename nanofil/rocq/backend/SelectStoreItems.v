(** A store reads its payload even when the allocator folds a
    [[flight]] into the address check. The payload can be the index
    itself, but its class rules out the erased pointer. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps EmitInst Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64Compiled Amd64AuditEffect
  Located LocatedAllocation SelectDriver SelectFamilies SelectAccessSource SelectLiteral
  SelectLoadForm SelectStoreForm SelectAccessStep SelectOffset SelectAccessInputs.
From Backend Require SelectAddressItems SelectJumpInput SelectLoadItems SelectAccessItems
  SelectObligations Amd64Frame Amd64AuditCompiler Encode SelectFrameEncoding SelectRep
  SelectFusedChecks LocatedBindings LocatedCuts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** Validation rejects a raw pointer store without shadow effects.
    The scalar selector also excludes the extended floating format. *)
Lemma scalar md classes w v q : w <> Wx -> valid_inst md classes (RawStore w 0 v (Tmp q)) = true ->
  exists z k, scalar_store_size w = Some z /\ Semantics.width_value_class w = Some k /\
    operand_size z = fst (access_size_align (XWidth w)) /\ valid_use classes k v = true /\
    (k = W \/ k = L \/ k = Single \/ k = Double).
Proof.
  intros Small Good. destruct w; try contradiction; try discriminate.
  all: apply andb_true_iff in Good as [Use _]; do 2 eexists; repeat split; eauto.
Qed.

Lemma payload_class f k v : (k = W \/ k = L \/ k = Single \/ k = Double) ->
  valid_use (temp_defs f) k (Tmp v) = true ->
  exists h, In (v,h) (temp_defs f) /\ proof_class h = false /\ h <> P /\ (h = k \/ (k = W /\ h = L)).
Proof.
  intros Class. unfold valid_use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
  destruct (lookup_some_in _ _ _ _ E) as (a & Same & Def). apply name_eqb_true in Same. subst a.
  intro Good. exists h. split; [exact Def|]. destruct Class as [-> | [-> | [-> | ->]]];
    destruct h; try discriminate; repeat split; auto; discriminate.
Qed.

Section File.
Context (md : Syntax.module) (sy : symbols) (x : plan_item).
Let f := fn x.
Let pl := lowered x.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some pl.
Hypothesis C : allocated_context sy f pl = Some (context x).

Lemma payload eb e p donor ptr delta side n r al w v k :
  In eb (allocated_blocks pl) -> In e (eb_insts eb) ->
  form p n r al (AStore w 0 v (AtValue (Tmp ptr))) donor ptr delta side e ->
  inputs x p ptr delta n r al -> (k = W \/ k = L \/ k = Single \/ k = Double) ->
  valid_use (temp_defs f) k v = true -> store_value x v k = true.
Proof.
  intros B I Shape Inputs Class Use. destruct v as [v|z|]; [|reflexivity|discriminate].
  destruct (payload_class _ _ _ Class Use) as (h & D & H & NotPtr & Width).
  assert (Live : In v (materialized f (allocated_blocks pl))).
  { destruct Shape as [i side|i j erased t y donor CopyOnly].
    - eapply SelectAccessItems.plain; [exact Low|exact B|exact I|now left|exact D|exact H].
    - destruct Inputs as (_ & _ & _ & _ & _ & _ & _ & Temp & _).
      apply existsb_exists in Temp as ([a t0] & Decl & Test).
      apply andb_true_iff in Test as [Name TypeOK]. apply name_eqb_true in Name. cbn [fst] in Name. subst a.
      assert (Ptr : t0 = P) by (destruct t0; discriminate || reflexivity). subst t0.
      assert (Distinct : v <> erased).
      { intros ->. apply NotPtr. exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M)
          (LocatedBindings.inventory_in _ _ D) Decl). }
      destruct (SelectAccessItems.folded _ _ _ _ _ _ _ _ _ _ B I) as (pb & PB & _ & Access & _ & Keep).
      eapply SelectFusedChecks.material_input; [exact Low|exact PB|exact Access|now left| |exact (LocatedBindings.inventory_in _ _ D)|exact H].
      apply Keep. right. split; [exact Distinct|now left]. }
  destruct (SelectAddressItems.home _ _ _ (proj1 (SelectJumpInput.home md sy x V M Low C _ _ D H Live)))
    as (K & T & Loc). change (temp x v h = true) in T.
  cbn [store_value]. rewrite K,Loc,!andb_true_r. destruct Width as [-> | [-> ->]];
    rewrite T; [reflexivity|apply orb_true_iff; right; reflexivity].
Qed.

(** The source check must authorize a write. It must cover every
    byte stored, even when the store uses only part of a register. *)
Lemma complete eb e p donor ptr delta side n r al w v :
  Amd64Frame.frame_encodable (rc_cx (context x)) -> In eb (allocated_blocks pl) -> In e (eb_insts eb) ->
  form p n r al (AStore w 0 v (AtValue (Tmp ptr))) donor ptr delta side e ->
  w <> Wx -> store_item x e = true.
Proof.
  intros Frame B I Shape Small.
  destruct (transfer md sy x V M Low C Frame _ _ _ _ _ _ _ _ _ _ _
    (fun q => RawStore w 0 v (Tmp q)) (XWidth w) Write B I Shape eq_refl
    (fun q i => store_source i q _ _ _) (fun _ => eq_refl))
    as ([Inputs Supply] & Bound & Permit & b & q & Block & At & Valid).
  destruct (scalar _ _ _ _ _ Small Valid) as (z & k & Size & Class & Bytes & Use & Width).
  pose proof (payload _ _ _ _ _ _ _ _ _ _ _ _ _ B I Shape Inputs Width Use) as Stored.
  destruct Inputs as (Base & Off & Temp & Kept & [slot Slot] & Link & Kind & Ptr).
  assert (R : r = Write) by (destruct r; discriminate || reflexivity). subst r.
  assert (Ok : store_ok x p ptr delta n al v w = true).
  { unfold store_ok. rewrite Size,Class,Base,Slot,Off,Link,Kind,Bytes,(proj2 (Z.leb_le _ _) Bound),Temp,Kept,Stored.
    destruct delta; [destruct Ptr as [-> ->]; reflexivity|now rewrite (proj2 (name_eqb_true _ _) Ptr)]. }
  inversion Shape; subst.
  - destruct side; exact Ok.
  - destruct t; cbn [store_item adjust_op index_args ck_write ck_size ck_align rights_write];
      cbn [supplies_lower] in Supply; repeat rewrite (proj2 (name_eqb_true _ _) eq_refl);
      try rewrite Supply; exact Ok.
Qed.
End File.

(** ## The remaining source test

    A flight may take its address and its [[lower]] from different
    inputs. The compiler keeps the donor in a frame slot. Validation establishes the write permission. *)
Definition scalar_width w := match w with Wx => false | _ => true end.
Definition ordinary e := match e with
  | EPlain _ (PInst (FFused (HalfCheck _ 0 _ _ _ | Check 0 _ _ _) (AStore w 0 _ (AtValue (Tmp _)))))
  | EFlightFused _ _ _ Copy [FValue _] (LowerOf (Tmp _)) _ (AStore w 0 _ (AtValue (Tmp _))) => scalar_width w
  | EFlightFused _ _ _ (Add | Sub) [FAddress (Tmp _); FValue _] (LowerOf (Tmp _)) _
      (AStore w 0 _ (AtValue (Tmp _))) => scalar_width w
  | _ => false end.

Lemma necessary x e : store_item x e = true -> ordinary e = true.
Proof.
  unfold store_item. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: rewrite ?andb_true_iff; intro H; repeat match goal with A : _ /\ _ |- _ => destruct A end;
    match goal with S : store_ok _ _ _ _ _ _ _ ?w = true |- _ =>
      destruct w; try discriminate S; cbn [ordinary scalar_width]; reflexivity end.
Qed.

Lemma sufficient md sy x eb e : valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function sy (fn x) = Some (lowered x) -> allocated_context sy (fn x) (lowered x) = Some (context x) ->
  Amd64Frame.frame_encodable (rc_cx (context x)) -> In eb (allocated_blocks (lowered x)) ->
  In e (eb_insts eb) -> ordinary e = true -> store_item x e = true.
Proof.
  intros V M Low C Frame B I. unfold ordinary.
  repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: intro Small.
  all: try match goal with ck : check_kind |- _ =>
    destruct (SelectAccessItems.folded _ _ _ _ _ _ _ _ _ _ B I) as (pb & _ & _ & _ & Place & _);
    injection Place as <-; destruct ck as [bytes [] al] end.
  all: lazymatch type of I with
    | In (EPlain ?i (PInst (FFused (Check _ ?n ?r ?al) (AStore ?w _ ?v (AtValue (Tmp ?p)))))) _ =>
        eapply (complete md sy x V M Low C _ _ _ _ _ _ _ _ _ _ _ _ Frame B I
          (direct p n r al (AStore w 0 v (AtValue (Tmp p))) i None))
    | In (EPlain ?i (PInst (FFused (HalfCheck ?bd _ ?n ?r ?al) (AStore ?w _ ?v (AtValue (Tmp ?p)))))) _ =>
        eapply (complete md sy x V M Low C _ _ _ _ _ _ _ _ _ _ _ _ Frame B I
          (direct p n r al (AStore w 0 v (AtValue (Tmp p))) i (Some bd)))
    | In (EFlightFused ?i ?j ?ptr ?o ?args (LowerOf (Tmp ?p)) (mkKind ?n ?write ?al) ?a) _ =>
        let t := match o with Copy => constr:(Unchanged) | Add => constr:(Increase) | Sub => constr:(Decrease) end in
        let base := match args with [FValue _] => constr:(p) | [FAddress (Tmp ?b);_] => constr:(b) end in
        let y := match args with [FValue ?v] => constr:(v) | [_;FValue ?v] => constr:(v) end in
        eapply (complete md sy x V M Low C _ _ _ _ _ _ _ _ _ _ _ _ Frame B I
          (indexed base n (if write then Write else Read) al a i j ptr t y p ltac:(congruence)))
  end; intro E; subst; discriminate.
Qed.

Lemma local_lines x e label : store_item x e = true -> forallb no_local (reinst_lines (context x) label e) = true.
Proof.
  intro Item. destruct (store_shape _ _ Item) as (p & donor & ptr & delta & side & n & al & v & w & _ & Ok & Lines & _).
  rewrite Lines. apply SelectLoadItems.local_check. unfold store_ok in Ok.
  destruct w,v; try discriminate Ok; cbn [rraw_store EmitInst.width_value_class width_suffix];
    repeat match goal with
    | |- forallb _ (rload _ _ _ _ ++ _) = _ => rewrite forallb_app,SelectLoadItems.load
    | |- context [match nm_find ?n ?m with Some _ => _ | None => _ end] => destruct (nm_find n m)
    | |- context [match integer_immediate ?h ?n with Some _ => _ | None => _ end] => destruct (integer_immediate h n)
    end; reflexivity.
Qed.

Definition residual := SelectLoadItems.access_test ordinary.

Theorem enumerated md os x : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> Amd64Frame.frame_encodable (rc_cx (context x)) ->
  (fam_store x = true <-> residual x = true).
Proof. exact (SelectLoadItems.access_iff md os x _ _ necessary (sufficient md) local_lines). Qed.

Theorem encoded md os pad obj x : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (Amd64AuditCompiler.output_lines os) = inl obj -> In x (items md) ->
  (fam_store x = true <-> residual x = true).
Proof. intros V B E M. exact (enumerated _ _ _ V B M (SelectLoadItems.frame _ _ _ _ _ V B E M)). Qed.

From Nanofil Require Import IRNotation Values Memory.

(** These functions use the same integer as the address input and
    the stored value. We check both the store rule and the complete
    selector on the instruction the compiler emits. *)
Definition emitted_access f op := let md := [IFunc f] in valid md = Some true /\
  match force_pieces (module_code_allocated md) with
  | Some os => match Encode.encode_lines false (Amd64AuditCompiler.output_lines os) with
    | inl _ => true | _ => false end
  | None => false end = true /\
  forallb (family md) (items md) = true /\
  existsb (fun x => match action x with
    | Instruction _ _ _ (EFlightFused _ _ _ o _ _ _ a) =>
        match o,op with Add,Add | Sub,Sub | Copy,Copy => true | _,_ => false end &&
        match a with AStore _ _ _ _ => fam_store x | ALoad _ _ _ _ _ => fam_load x | _ => false end
    | _ => false end) (items md) = true.

Definition copy_store donor := ir_fn{ "export" "copied"(P %"p", P %"other", L %"bits") -> RVoid {
  @"entry": (Flight (TAtom "field") Copy [FValue (Tmp (TAtom "bits"))] (LowerOf (Tmp donor)));
    %"q" : A = (Check 0 8 Write 1) %"field";
    store Wl [%"q" + 0] <- %"bits" => ret void
} }.

Example copied : emitted_access (copy_store (TAtom "p")) Copy /\ emitted_access (copy_store (TAtom "other")) Copy.
Proof. vm_compute. repeat split. Qed.

(** The integer names the first object. Changing only the donor to
    the second object must trap before the store. A read-only donor
    must also trap even when the address is in bounds. *)
Definition access_result f base other offset :=
  let ge := mkGenv [IFunc f] [] free_res in
  let m := mkMem (fun a => if a =? 4096 then 17 else if a =? 8192 then 23 else 0)
    [mkRegion (Oid 4096 O) 4112 Heap Live; mkRegion (Oid 8192 O) 8208 Heap Live]
    (fun _ => CNone) (fun _ => None) in
  let advance s := match s with Next c => step ge c | _ => s end in
  match call_frame f [WPtr base; WPtr other; WInt offset] with
  | Some fr => advance (advance (advance (step ge (mkConfig fr [] m 1))))
  | None => Stuck "entry" end.

Definition copy_result donor other := access_result (copy_store donor) (mkPtr 4096 (Obj (Oid 4096 O))) other 4096.

Example donor_check : let other := mkPtr 8192 (Obj (Oid 8192 O)) in
  match copy_result (TAtom "p") other with Next c => load_bytes (c_mem c) 4096 8 | _ => 0 end = 4096 /\
  copy_result (TAtom "other") other = Done (Trap OutOfBounds) /\
  copy_result (TAtom "other") (mkPtr 4096 (Ro (Oid 4096 O))) = Done (Trap Readonly).
Proof. vm_compute. repeat split. Qed.

Definition indexed_store o donor := ir_fn{ "export" "indexed"(P %"p", P %"other", L %"i") -> RVoid {
  @"entry": (Flight (TAtom "field") o [FAddress (Tmp (TAtom "p")); FValue (Tmp (TAtom "i"))] (LowerOf (Tmp donor)));
    %"q" : A = (Check 0 8 Write 1) %"field";
    store Wl [%"q" + 0] <- %"i" => ret void
} }.

Definition indexed_load o donor := ir_fn{ "export" "indexed"(P %"p", P %"other", L %"i") -> (RClass L) {
  @"entry": (Flight (TAtom "field") o [FAddress (Tmp (TAtom "p")); FValue (Tmp (TAtom "i"))] (LowerOf (Tmp donor)));
    %"q" : A = (Check 0 8 Read 1) %"field";
    %"x" : L = (RawLoad LdL 0) %"q" => ret %"x"
} }.

Example other_lower : let d := TAtom "other" in
  emitted_access (indexed_store Add d) Add /\ emitted_access (indexed_store Sub d) Sub /\
  emitted_access (indexed_load Add d) Add /\ emitted_access (indexed_load Sub d) Sub /\
  emitted_access (indexed_store Add (TAtom "p")) Add.
Proof. vm_compute. repeat split. Qed.

(** Adding or subtracting 4096 reaches the other object. Only its
    donor permits that access. An offset of zero reverses the result. *)
Definition crosses o x y expected :=
  let run f d := access_result (f o (TAtom d)) (mkPtr x (Obj (Oid x O))) (mkPtr y (Obj (Oid y O))) in
  match run indexed_store "other" 4096 with Next c => load_bytes (c_mem c) y 8 | _ => 0 end = 4096 /\
  match run indexed_load "other" 4096 with Next c => lookup (TAtom "x") (fr_env (c_frame c)) | _ => None end = Some (WInt expected) /\
  run indexed_store "p" 4096 = Done (Trap OutOfBounds) /\ run indexed_load "p" 4096 = Done (Trap OutOfBounds) /\
  run indexed_store "other" 0 = Done (Trap OutOfBounds) /\ run indexed_load "other" 0 = Done (Trap OutOfBounds) /\
  match run indexed_store "p" 0 with Next c => load_bytes (c_mem c) x 8 | _ => 1 end = 0 /\
  match run indexed_load "p" 0 with Next _ => true | _ => false end = true.

Example both_directions : crosses Add 4096 8192 23 /\ crosses Sub 8192 4096 17.
Proof. vm_compute. repeat split. Qed.
