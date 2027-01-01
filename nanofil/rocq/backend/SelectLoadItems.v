(** The allocator can spill the result of a scalar load, or let it
    overwrite its pointer. Both choices pass the selector. What still
    matters is which address the flight computes and which check the
    source used before preparation. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitOps EmitInst Regs Amd64Survives
  Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64Compiled Amd64AuditEffect
  Amd64Guarded Located LocatedAllocation SelectDriver SelectFamilies SelectAccessSource
  SelectLoadForm SelectAccessStep SelectAccessSetup SelectOffset SelectAccessInputs SelectLayout SelectWindows.
From Backend Require Amd64FullCheck.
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

Lemma complete md sy x eb e p donor ptr delta side n r al d k t :
  valid md = Some true -> In (IFunc (fn x)) md -> lower_function sy (fn x) = Some (lowered x) ->
  allocated_context sy (fn x) (lowered x) = Some (context x) -> Amd64Frame.frame_encodable (rc_cx (context x)) ->
  In eb (allocated_blocks (lowered x)) -> In e (eb_insts eb) ->
  form p n r al (ALoad d k t 0 (AtValue (Tmp ptr))) donor ptr delta side e -> t <> LdX -> load_item x e = true.
Proof.
  intros V M Low C Frame B I Shape Small.
  destruct (transfer md sy x V M Low C Frame _ _ _ _ _ _ _ _ _ _ _
    (fun q => Let d k (RawLoad t 0) [Tmp q]) (XLoad t) Read B I Shape eq_refl
    (fun q i => load_source i q _ _ _ _) (fun _ => eq_refl))
    as (((Base & Off & Temp & Kept & [slot Slot] & Link & Kind & Ptr) & Supply) & Bound & _ & b & q & Block & At & Valid).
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
      cbn [supplies_lower] in Supply; repeat rewrite (proj2 (name_eqb_true _ _) eq_refl);
      try rewrite Supply; exact Ok.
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

Lemma local_check rc p donor delta side n r al tail : forallb no_local tail = true ->
  forallb no_local (SelectAccessRun.checked_lines_from rc p donor delta side n r al tail) = true.
Proof.
  intro Tail. unfold SelectAccessRun.checked_lines_from. rewrite !forallb_app,setup,Tail,!andb_true_iff.
  repeat split.
  - unfold rlower_load,lower_load,slot_load,with_slot. destruct (slot _ _); reflexivity.
  - unfold guard_lines,heap_check,Amd64Access.aligned_check,access_check,upper_check,write_check,align_check.
    destruct side as [[]|],r; cbn [ck_align ck_write rights_write];
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.

Lemma local_lines x e label : load_item x e = true -> forallb no_local (reinst_lines (context x) label e) = true.
Proof.
  intro Item. destruct (load_shape _ _ Item) as (p & donor & ptr & delta & side & n & r & al & d & k & t & _ & Ok & Lines & _).
  rewrite Lines. apply local_check. unfold load_ok in Ok.
  destruct (SelectLoadLine.scalar_load t k) eqn:Size; [|discriminate].
  unfold rraw_load,slot_store,with_slot. cbn zeta. destruct (nm_find d _); [|destruct (slot _ (KTmp d))];
    destruct t as [| | | |[]],k; discriminate Size || reflexivity.
Qed.

(** ## The remaining source test

    The flight may take its lower from a different pointer. The allocator
    keeps both inputs, and fusion checks that the raw access reads
    the result of the flight. *)
Definition scalar_type t := match t with LdX => false | _ => true end.
Definition ordinary e := match e with
  | EPlain _ (PInst (FFused (HalfCheck _ 0 _ _ _ | Check 0 _ _ _) (ALoad _ _ t 0 (AtValue (Tmp _)))))
  | EFlightFused _ _ _ Copy [FValue _] (LowerOf (Tmp _)) _ (ALoad _ _ t 0 (AtValue (Tmp _))) => scalar_type t
  | EFlightFused _ _ _ (Add | Sub) [FAddress (Tmp _); FValue _] (LowerOf (Tmp _)) _
      (ALoad _ _ t 0 (AtValue (Tmp _))) => scalar_type t
  | _ => false end.

Lemma necessary x e : load_item x e = true -> ordinary e = true.
Proof.
  unfold load_item. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: rewrite ?andb_true_iff; intro H; repeat match goal with A : _ /\ _ |- _ => destruct A end;
    match goal with L : load_ok _ _ _ _ _ _ _ _ _ ?t = true |- _ =>
      destruct t; try discriminate L; cbn [ordinary scalar_type]; reflexivity end.
Qed.

Lemma sufficient md sy x eb e : valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function sy (fn x) = Some (lowered x) -> allocated_context sy (fn x) (lowered x) = Some (context x) ->
  Amd64Frame.frame_encodable (rc_cx (context x)) -> In eb (allocated_blocks (lowered x)) ->
  In e (eb_insts eb) -> ordinary e = true -> load_item x e = true.
Proof.
  intros V M Low C Frame B I. unfold ordinary.
  repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v; try discriminate end.
  all: intro Small.
  all: try match goal with ck : check_kind |- _ =>
    destruct (SelectAccessItems.folded _ _ _ _ _ _ _ _ _ _ B I) as (pb & _ & _ & _ & Place & _);
    injection Place as <-; destruct ck as [bytes [] al] end.
  all: lazymatch type of I with
    | In (EPlain ?i (PInst (FFused (Check _ ?n ?r ?al) (ALoad ?d ?k ?t _ (AtValue (Tmp ?p)))))) _ =>
        exact (complete md sy x _ _ _ _ _ _ _ _ _ _ _ _ _ V M Low C Frame B I
          (direct p n r al (ALoad d k t 0 (AtValue (Tmp p))) i None) ltac:(intro E; subst; discriminate))
    | In (EPlain ?i (PInst (FFused (HalfCheck ?bd _ ?n ?r ?al) (ALoad ?d ?k ?t _ (AtValue (Tmp ?p)))))) _ =>
        exact (complete md sy x _ _ _ _ _ _ _ _ _ _ _ _ _ V M Low C Frame B I
          (direct p n r al (ALoad d k t 0 (AtValue (Tmp p))) i (Some bd)) ltac:(intro E; subst; discriminate))
    | In (EFlightFused ?i ?j ?ptr ?o ?args (LowerOf (Tmp ?p)) (mkKind ?n ?w ?al) ?a) _ =>
        let t := match o with Copy => constr:(Unchanged) | Add => constr:(Increase) | Sub => constr:(Decrease) end in
        let base := match args with [FValue _] => constr:(p) | [FAddress (Tmp ?b);_] => constr:(b) end in
        let y := match args with [FValue ?v] => constr:(v) | [_;FValue ?v] => constr:(v) end in
        exact (complete md sy x _ _ _ _ _ _ _ _ _ _ _ _ _ V M Low C Frame B I
          (indexed base n (if w then Write else Read) al a i j ptr t y p ltac:(congruence)) ltac:(intro E; subst; discriminate))
  end.
Qed.

(** Fusion always consumes a raw operation after the guard. A folded
    address adds a flight before it. Neither instruction can hide a
    rewritten check, and preparation never produces a half check. *)

Lemma position xs es off e tail : covers selected_chunk xs es -> nth_error es off = Some e ->
  selected_chunk (firstn (source_count e) (skipn (preceding (firstn off es)) (xs ++ tail))) e.
Proof.
  intro Cover. revert off. induction Cover as [|ys a rest more Pick Next IH]; intros [|off] At; try discriminate.
  - injection At as ->. cbn [firstn preceding fold_right skipn].
    rewrite <- (selected_length _ _ Pick),<- app_assoc,firstn_app,firstn_all,Nat.sub_diag,app_nil_r. exact Pick.
  - cbn [firstn]. unfold preceding. cbn [fold_right].
    rewrite <- (selected_length _ _ Pick),<- app_assoc,skipn_app,skipn_all2 by lia.
    rewrite Nat.add_comm,Nat.add_sub. exact (IH off At).
Qed.

Lemma window sy f pl n eb off e b : lower_function sy f = Some pl ->
  nth_error (allocated_blocks pl) n = Some eb -> nth_error (eb_insts eb) off = Some e ->
  nth_error (fn_blocks f) n = Some b ->
  selected_chunk (map prepared_check (firstn (source_count e)
    (skipn (preceding (firstn off (eb_insts eb))) (filter unlocated (b_insts b))))) e.
Proof.
  intros Low Block At Here. pose proof (lower_aligned _ _ _ Low) as Al.
  assert (Match : exists gs, aligned pl b eb gs).
  { clear Low. revert n Block Here. induction Al as [|x y xs ys A Rest IH]; intros [|n] Block Here; try discriminate.
    - injection Block as ->. injection Here as ->. exact A.
    - exact (IH n Block Here). }
  destruct Match as (gs & _ & _ & Body & Code & _ & _ & Groups).
  assert (Prep : forall xs, prepared_insts xs = map prepared_check (filter unlocated xs)).
  { induction xs as [|i xs IH]; [reflexivity|]. destruct i; cbn [filter unlocated map]; rewrite <- IH; reflexivity. }
  rewrite Code in At |- *. rewrite Body,filter_app,<- firstn_map,<- skipn_map,map_app,<- !Prep.
  exact (position _ _ _ _ _ (intervals_cover _ Groups) At).
Qed.

Lemma raw i q p a : proven_access Heap (prepared_check i) q p = Some a -> source_check true i = true.
Proof.
  destruct (Amd64FullCheck.prepared_cases i) as [Same|(d & lo & hi & r & al & args & Full & _)];
    [rewrite Same|rewrite Full; discriminate].
  intro Access. unfold source_check. repeat match goal with
  | |- (match ?v with _ => _ end) = _ => destruct v; try reflexivity
  end; discriminate.
Qed.

Definition guard_only e xs := match e with
  | EPlain _ (PInst (FFused (HalfCheck _ 0 _ _ _) a)) =>
      match access_place a with AtValue _ => true | _ => forallb (source_check true) xs end
  | EPlain _ (PInst (FFused (Check 0 _ _ _) a)) =>
      match access_place a, xs with AtValue _, i :: _ => source_check true i | _,_ => forallb (source_check true) xs end
  | EFlightFused _ _ _ _ _ _ _ a =>
      match access_place a, xs with AtValue _, _ :: i :: _ => source_check true i | _,_ => forallb (source_check true) xs end
  | _ => forallb (source_check true) xs end.

Lemma only_guard xs e : selected_chunk (map prepared_check xs) e ->
  forallb (source_check true) xs = guard_only e xs.
Proof.
  intro Pick. destruct e as [idx [[|op a| |]|]|i j d op args lw [n w al] a]; try reflexivity.
  - destruct op; try reflexivity;
      match goal with |- context [FFused (Check ?z _ _ _) _] => destruct z
                      | |- context [FFused (HalfCheck _ ?z _ _ _) _] => destruct z end; try reflexivity;
      cbn [guard_only]; destruct (access_place a) as [p|] eqn:Place; try reflexivity.
    all: match type of Pick with
    | selected_chunk _ (EPlain _ (PInst (FFused (Check _ ?n ?r ?al) _))) =>
        destruct (selected_check _ _ [] _ None n r al _ Pick Place (conj eq_refl eq_refl)) as (q & old & u & Eq & U & _)
    | selected_chunk _ (EPlain _ (PInst (FFused (HalfCheck ?bd _ ?n ?r ?al) _))) =>
        destruct (selected_check _ _ [] _ (Some bd) n r al _ Pick Place (conj eq_refl eq_refl)) as (q & old & u & Eq & U & _)
    end.
    all: destruct xs as [|g [|t [|h xs]]]; try discriminate; injection Eq as G <-;
      cbn [forallb]; rewrite (raw _ _ _ _ U),!andb_true_r; try reflexivity.
    destruct (Amd64FullCheck.prepared_cases g) as [Same|(z & lo' & hi' & r' & al' & vs & Full & _)];
      [rewrite Same in G; subst; reflexivity|rewrite Full in G; discriminate].
  - cbn [guard_only]. destruct (access_place a) as [p|] eqn:Place; [|reflexivity].
    destruct (selected_check _ _ [Flight d op args lw] _ None n (if w then Write else Read) al _ Pick Place
      ltac:(destruct w; repeat split)) as (q & old & u & Eq & U & _).
    destruct xs as [|f [|g [|t [|h xs]]]]; try discriminate. injection Eq as F G <-.
    destruct (Amd64FullCheck.prepared_cases f) as [Same|(z & lo & hi & r' & al' & vs & Full & _)];
      [rewrite Same in F; subst|rewrite Full in F; discriminate].
    cbn [forallb source_check]. now rewrite (raw _ _ _ _ U),!andb_true_r.
Qed.

Definition access_test test x := match action x with
  | Instruction ord eb off e => test e &&
    match nth_error (fn_blocks (fn x)) ord with
    | Some b => guard_only e (firstn (source_count e)
        (skipn (preceding (firstn off (eb_insts eb))) (filter unlocated (b_insts b))))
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
  destruct (nth_error _ _) as [b|] eqn:Here; [|now rewrite !andb_false_r].
  assert (Item : (simple e = true -> test x e = true) /\
      selected_chunk (map prepared_check (firstn (source_count e)
        (skipn (preceding (firstn off (eb_insts eb))) (filter unlocated (b_insts b))))) e).
  { apply (SelectObligations.enumerated Built) in Member as
      (i & f & pl & rc & code & a & At & _ & Low & C & _ & _ & -> & Need).
    cbn [action] in Act. subst a.
    destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
    injection Eq as <- <- <- <-.
    split; [|exact (window _ _ _ _ _ _ _ _ Low Block Op Here)].
    exact (Give _ (Item i f pl rc (Instruction n eb off e)) eb e V (nth_error_In _ _ At) Low C Frame
      (nth_error_In _ _ Block) (nth_error_In _ _ Op)). }
  destruct Item as [Item Pick]. unfold original_at. rewrite (only_guard _ _ Pick),!andb_true_iff. split.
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
