(** The allocator can spill the result of a scalar load, or let it
    overwrite its pointer. Both choices pass the selector. What still
    matters is which address the flight computes and which check the
    source used before preparation. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps EmitInst Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64Compiled Amd64AuditEffect
  Amd64Guarded Located LocatedAllocation SelectDriver SelectFamilies SelectAccessSource
  SelectLoadForm SelectAccessStep SelectAccessSetup SelectOffset SelectAccessInputs.
From Backend Require SelectAddressItems SelectJumpInput SelectLoadLine SelectAccessItems
  SelectObligations Amd64Frame Amd64AuditCompiler Encode SelectFrameEncoding SelectRep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma scalar t k : t <> LdX -> op_result_ok (RawLoad t 0) k = true ->
  proof_class k = false /\ exists z, SelectLoadLine.scalar_load t k = Some z /\
  operand_size z = fst (access_size_align (XLoad t)).
Proof.
  intros Small Good. destruct t as [| | | |[]],k; try contradiction; try discriminate.
  all: split; [reflexivity|eexists; split; reflexivity].
Qed.

Lemma complete md sy x eb e p ptr delta side n r al d k t :
  valid md = Some true -> In (IFunc (fn x)) md -> lower_function sy (fn x) = Some (lowered x) ->
  allocated_context sy (fn x) (lowered x) = Some (context x) -> Amd64Frame.frame_encodable (rc_cx (context x)) ->
  In eb (allocated_blocks (lowered x)) -> In e (eb_insts eb) ->
  form p n r al (ALoad d k t 0 (AtValue (Tmp ptr))) ptr delta side e -> t <> LdX -> load_item x e = true.
Proof.
  intros V M Low C Frame B I Shape Small.
  destruct (transfer md sy x V M Low C Frame _ _ _ _ _ _ _ _ _ _
    (fun q => Let d k (RawLoad t 0) [Tmp q]) (XLoad t) Read B I Shape eq_refl
    (fun q i => load_source i q _ _ _ _) (fun _ => eq_refl))
    as ((Base & Off & Temp & Kept & [slot Slot] & Link & Kind & Ptr) & Bound & _ & b & q & Block & At & Valid).
  assert (Good : op_result_ok (RawLoad t 0) k = true).
  { destruct k; cbn [valid_inst] in Valid; repeat rewrite andb_true_iff in Valid; tauto. }
  destruct (scalar _ _ Small Good) as (Class & z & Size & Bytes).
  assert (Def : In (d,k) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Block|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact At|now left]. }
  assert (Live : In d (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. exists e. split; [exact I|destruct Shape; now left]. }
  destruct (SelectAddressItems.home _ _ _ (proj1 (SelectJumpInput.home md sy x V M Low C _ _ Def Class Live)))
    as (Kd & Td & Dest). change (temp x d k = true) in Td.
  assert (Ok : load_ok x p ptr delta n r al d k t = true).
  { unfold load_ok. rewrite Size,Base,Dest,Slot,Off,Link,Kind,Bytes,(proj2 (Z.leb_le _ _) Bound),Temp,Kept,Td,Kd.
    destruct delta; [destruct Ptr as [-> ->]; reflexivity|now rewrite (proj2 (name_eqb_true _ _) Ptr)]. }
  inversion Shape; subst.
  - destruct side; exact Ok.
  - destruct t0,r; cbn [load_item adjust_op index_args ck_write ck_size ck_align rights_write];
      repeat rewrite (proj2 (name_eqb_true _ _) eq_refl); exact Ok.
Qed.

(** The address setup and the access have no local calls. A branch
    to the failure handler stays in the same function. *)
Lemma load rc v h r : forallb no_local (rload rc v h r) = true.
Proof.
  destruct v; unfold rload; destruct (class_half h); try reflexivity.
  - destruct (nm_find _ _); [reflexivity|]. unfold with_slot. destruct (slot _ _); reflexivity.
  - unfold load_const_reg. repeat match goal with |- context [if ?v then _ else _] => destruct v end; reflexivity.
Qed.

Lemma setup rc p delta : forallb no_local (address_lines rc p delta) = true.
Proof.
  assert (Into : forall n, forallb no_local (rload_into rc (Tmp n) false "rax" "eax") = true).
  { intro n. unfold rload_into,with_slot. destruct (nm_find n _) as [r|]; [destruct r|destruct (slot _ _)]; reflexivity. }
  destruct delta as [[[] [n|z|g]]|]; [..|apply load].
  all: cbn [address_lines adjust_op index_args rflight_addr_into flight_arg_val rsub_into radd_into ralu_comm_into andb];
    repeat match goal with
    | |- forallb _ (_ ++ _) = _ => rewrite forallb_app,andb_true_iff; split
    | |- forallb _ (rload _ _ _ _) = _ => apply load
    | |- forallb _ (rload_into _ (Tmp _) _ _ _) = _ => apply Into
    | |- forallb _ (rload_into _ (Const _) _ _ _) = _ => unfold rload_into,load_const_reg; cbn zeta
    | |- context [match ?y with Some _ => _ | None => _ end] => destruct y
    | |- context [if ?b then _ else _] => destruct b
    end; reflexivity.
Qed.

Lemma local_check rc p delta side n r al tail : forallb no_local tail = true ->
  forallb no_local (SelectAccessRun.checked_lines rc p delta side n r al tail) = true.
Proof.
  intro Tail. unfold SelectAccessRun.checked_lines. rewrite !forallb_app,setup,Tail,!andb_true_iff.
  repeat split.
  - unfold rlower_load,lower_load,slot_load,with_slot. destruct (slot _ _); reflexivity.
  - unfold guard_lines,heap_check,Amd64Access.aligned_check,access_check,upper_check,write_check,align_check.
    destruct side as [[]|],r; cbn [ck_align ck_write rights_write];
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma local_lines x e label : load_item x e = true -> forallb no_local (reinst_lines (context x) label e) = true.
Proof.
  intro Item. destruct (load_shape _ _ Item) as (p & ptr & delta & side & n & r & al & d & k & t & Ok & Lines & _).
  rewrite Lines. apply local_check. unfold load_ok in Ok.
  destruct (SelectLoadLine.scalar_load t k) eqn:Size; [|discriminate].
  unfold rraw_load,slot_store,with_slot. cbn zeta. destruct (nm_find d _); [|destruct (slot _ (KTmp d))];
    destruct t as [| | | |[]],k; discriminate Size || reflexivity.
Qed.

(** ## The remaining source test

    A flight can legally take its lower from a different pointer.
    The indexed load rule needs the address and the lower to come
    from the same pointer. Fusion itself checks that the raw access
    reads the result of that flight. *)
Definition scalar_type t := match t with LdX => false | _ => true end.
Definition ordinary e := match e with
  | EPlain _ (PInst (FFused (HalfCheck _ 0 _ _ _ | Check 0 _ _ _) (ALoad _ _ t 0 (AtValue (Tmp _)))))
  | EFlightFused _ _ _ Copy [FValue _] (LowerOf (Tmp _)) _ (ALoad _ _ t 0 (AtValue (Tmp _))) => scalar_type t
  | EFlightFused _ _ _ (Add | Sub) [FAddress (Tmp p); FValue _] (LowerOf (Tmp base)) _
      (ALoad _ _ t 0 (AtValue (Tmp _))) => name_eqb p base && scalar_type t
  | _ => false end.

Lemma necessary x e : load_item x e = true -> ordinary e = true.
Proof.
  unfold load_item. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: rewrite ?andb_true_iff; intro H; repeat match goal with A : _ /\ _ |- _ => destruct A end;
    match goal with L : load_ok _ _ _ _ _ _ _ _ _ ?t = true |- _ =>
      destruct t; try discriminate L; cbn [ordinary scalar_type]; try reflexivity; now rewrite andb_true_r end.
Qed.

Lemma sufficient md sy x eb e : valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function sy (fn x) = Some (lowered x) -> allocated_context sy (fn x) (lowered x) = Some (context x) ->
  Amd64Frame.frame_encodable (rc_cx (context x)) -> In eb (allocated_blocks (lowered x)) ->
  In e (eb_insts eb) -> ordinary e = true -> load_item x e = true.
Proof.
  intros V M Low C Frame B I. unfold ordinary.
  repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: try (rewrite andb_true_iff,name_eqb_true; intros [-> Small]); try intro Small.
  all: try match goal with ck : check_kind |- _ =>
    destruct (SelectAccessItems.folded _ _ _ _ _ _ _ _ _ _ B I) as (pb & _ & _ & _ & Place & _);
    injection Place as <-; destruct ck as [bytes [] al] end.
  all: lazymatch type of I with
    | In (EPlain ?i (PInst (FFused (Check _ ?n ?r ?al) (ALoad ?d ?k ?t _ (AtValue (Tmp ?p)))))) _ =>
        exact (complete md sy x _ _ _ _ _ _ _ _ _ _ _ _ V M Low C Frame B I
          (direct p n r al (ALoad d k t 0 (AtValue (Tmp p))) i None) ltac:(intro E; subst; discriminate))
    | In (EPlain ?i (PInst (FFused (HalfCheck ?bd _ ?n ?r ?al) (ALoad ?d ?k ?t _ (AtValue (Tmp ?p)))))) _ =>
        exact (complete md sy x _ _ _ _ _ _ _ _ _ _ _ _ V M Low C Frame B I
          (direct p n r al (ALoad d k t 0 (AtValue (Tmp p))) i (Some bd)) ltac:(intro E; subst; discriminate))
    | In (EFlightFused ?i ?j ?ptr ?o ?args (LowerOf (Tmp ?p)) (mkKind ?n ?w ?al) ?a) _ =>
        let t := match o with Copy => constr:(Unchanged) | Add => constr:(Increase) | Sub => constr:(Decrease) end in
        let y := match args with [FValue ?v] => constr:(v) | [_;FValue ?v] => constr:(v) end in
        exact (complete md sy x _ _ _ _ _ _ _ _ _ _ _ _ V M Low C Frame B I
          (indexed p n (if w then Write else Read) al a i j ptr t y) ltac:(intro E; subst; discriminate))
  end.
Qed.

Definition access_test test x := match action x with
  | Instruction ord eb off e => test e &&
    match nth_error (fn_blocks (fn x)) ord with
    | Some b => original_at true b eb off e
    | None => false end
  | _ => false end.

Lemma access_iff md os x test simple :
  (forall x e, test x e = true -> simple e = true) ->
  (forall sy x eb e, valid md = Some true -> In (IFunc (fn x)) md ->
    lower_function sy (fn x) = Some (lowered x) -> allocated_context sy (fn x) (lowered x) = Some (context x) ->
    Amd64Frame.frame_encodable (rc_cx (context x)) -> In eb (allocated_blocks (lowered x)) ->
    In e (eb_insts eb) -> simple e = true -> test x e = true) ->
  (forall x e label, test x e = true -> forallb no_local (reinst_lines (context x) label e) = true) ->
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> Amd64Frame.frame_encodable (rc_cx (context x)) ->
  (access_family true test x = true <-> access_test simple x = true).
Proof.
  intros NeedShape Give Quiet V Built Member Frame. unfold access_family,access_test.
  destruct (action x) as [| |n eb off e| |] eqn:Act; try reflexivity.
  assert (Item : simple e = true -> test x e = true).
  { apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    exact (Give _ (Item i f pl rc (Instruction n eb off e)) eb e V (nth_error_In _ _ At) Low C Frame
      (nth_error_In _ _ Block) (nth_error_In _ _ Op)). }
  destruct (nth_error _ _); [|now rewrite !andb_false_r]. rewrite !andb_true_iff. split.
  - intros [H [Orig _]]. split; [exact (NeedShape _ _ H)|exact Orig].
  - intros [H Orig]. specialize (Item H). repeat split; try assumption.
    unfold emitted. rewrite Act. now apply Quiet.
Qed.

Definition residual := access_test ordinary.

Theorem enumerated md os x : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> Amd64Frame.frame_encodable (rc_cx (context x)) ->
  (fam_load x = true <-> residual x = true).
Proof. exact (access_iff md os x _ _ necessary (sufficient md) local_lines). Qed.

(** Successful encoding bounds the displacement of every frame slot,
    including the slot of a spilled index. *)
Lemma frame md os pad obj x : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (Amd64AuditCompiler.output_lines os) = inl obj -> In x (items md) ->
  Amd64Frame.frame_encodable (rc_cx (context x)).
Proof.
  intros V Built Enc Member.
  apply (SelectObligations.enumerated Built) in Member as
    (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & _).
  pose proof (nth_error_In _ _ At) as M.
  pose proof (SelectFrameEncoding.module_bound _ _ _ _ _ _ _ Built Enc M Low C) as Fits.
  apply (SelectFrameEncoding.frame_range _ _ _ _ _ V M Low C) in Fits.
  change (cx_size (rc_cx rc) <= 2147483648). unfold SelectRep.depth in Fits. lia.
Qed.

Theorem encoded md os pad obj x : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (Amd64AuditCompiler.output_lines os) = inl obj -> In x (items md) ->
  (fam_load x = true <-> residual x = true).
Proof. intros V B E M. exact (enumerated _ _ _ V B M (frame _ _ _ _ _ V B E M)). Qed.
