(** The stack backend emits each instruction of the plan in
    order. The register allocator also uses this code for a
    function that calls setjmp. We locate a reused access in
    those lines and prove that its effect agrees with the IR
    step at the [[validator]]'s live proof. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate Runtime.
From Backend Require Fuse.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Layout Amd64Checks Amd64Access Amd64Flow
  Amd64Flight Amd64RawLoad Amd64RawStore Amd64Shadow Amd64PointerLoad
  Amd64ReusedEvidence Amd64Reused Amd64ReusedPlan.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The lines for an instruction

    We find the instruction in its block, then find the block
    between the entry sequence and the exit paths. Both steps
    preserve the instruction index used by the emitter. *)

Definition contains_lines (whole part : list line) :=
  exists pre post, whole = pre ++ part ++ post.

Local Lemma inside_lines xs ys zs part :
  contains_lines ys part -> contains_lines (xs ++ ys ++ zs) part.
Proof.
  intros [pre [post ->]]. exists (xs ++ pre), (post ++ zs).
  now rewrite <- !app_assoc.
Qed.

Local Lemma in_instructions cx b i ins pi :
  In pi ins -> exists j, contains_lines (insts_lines cx b i ins) (inst_lines cx b j pi).
Proof.
  revert i. induction ins as [|head ins IH]; intros i Member; [contradiction|].
  cbn [insts_lines]. destruct Member as [<-|Rest].
  - exists i, []. eexists. reflexivity.
  - destruct (IH (i+1) Rest) as [j [pre [post Lines]]].
    exists j, (inst_lines cx b i head ++ pre), post. now rewrite Lines, <- app_assoc.
Qed.

Lemma stack_instruction pl b pi :
  In b (pl_blocks pl) -> In pi (pb_insts b) ->
  exists i, contains_lines (function_lines pl) (inst_lines (plan_ctx pl) (pb_label b) i pi).
Proof.
  intros Block Inst. set (cx := plan_ctx pl).
  destruct (in_instructions cx (pb_label b) 0 _ _ Inst) as [i Inside].
  set (part := inst_lines cx (pb_label b) i pi).
  assert (InBlock : contains_lines (block_lines cx b) part).
  { exact (inside_lines [label (block_label cx (pb_label b))] _ (jump_lines cx (pb_label b) _)
            _ Inside). }
  assert (Body : contains_lines (blocks_lines false cx (pl_blocks pl)) part).
  { apply in_split in Block as [left [right ->]]. unfold blocks_lines.
    rewrite flat_map_app. cbn [flat_map]. now apply inside_lines. }
  exists i. unfold function_lines, function_code. fold cx.
  match goal with
  | |- contains_lines (?a ++ ?b ++ ?c ++ ?d ++ blocks_lines _ _ _ ++ ?tail) _ =>
      pose proof (inside_lines (a ++ b ++ c ++ d) _ tail _ Body) as Result
  end.
  now rewrite <- !app_assoc in Result.
Qed.

Definition stack_reuse sy pl fr b q p ac (spec : ptr -> list line -> Prop) :=
  let code := function_lines pl in
  (setjmp_func (fr_fn fr) = true ->
     item_code_allocated sy (IFunc (fr_fn fr)) = Some code) /\
  exists i pp, let lines := inst_lines (plan_ctx pl) (b_label b) i (PInst (FReused ac)) in
    contains_lines code lines /\
    lookup p (fr_env fr) = Some (WPtr pp) /\ lookup q (fr_env fr) = Some (WPtr pp) /\
    spec pp lines.

Lemma stack_reuse_slice sy pl ge md fr m b raw q p x off need ac
    (spec : ptr -> list line -> Prop) :
  lower_function sy (fr_fn fr) = Some pl -> locals_sized pl ->
  reuse_site ge md fr m b raw q p ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  (forall pp i, slots_laid_out (plan_ctx pl) -> reused_source fr m raw q p pp ac ->
    spec pp (inst_lines (plan_ctx pl) (b_label b) i (PInst (FReused ac)))) ->
  stack_reuse sy pl fr b q p ac spec.
Proof.
  intros Lower Locals Site Raw Access Prove. split.
  - intro Setjmp. cbn [item_code_allocated]. now rewrite Lower, Setjmp.
  - destruct (reused_plan _ _ _ _ _ _ _ _ _ _ _ _ _ Lower Site Raw)
      as [pb [pp [other [Block [Label [Here Source]]]]]].
    pose proof Source as [P [Q [_ [Selected _]]]].
    rewrite Access in Selected. injection Selected as <-.
    destruct (stack_instruction _ _ _ Block Here) as [i InCode]. rewrite Label in InCode.
    exists i, pp. split; [exact InCode|]. split; [exact P|]. split; [exact Q|].
    exact (Prove pp i (proj1 (plan_frame_layout _ Locals)) Source).
Qed.

(** ## Executing the access

    A load updates the destination slot and a store updates
    the operand bytes. A pointer load uses the root of the
    checked pointer and also writes the destination root. *)

Theorem stack_reused_integer_load sy pl ge md fr m b q p d t k delta z :
  let cx := plan_ctx pl in
  let e := fr_env fr in
  let raw := Let d k (RawLoad t delta) [Tmp q] in
  let ac := ALoad d k t delta (AtValue (Tmp p)) in
  lower_function sy (fr_fn fr) = Some pl -> locals_sized pl ->
  reuse_site ge md fr m b raw q p ->
  integer_load t k = Some z -> Runtime.objects_fit (m_regions m) ->
  stack_reuse sy pl fr b q p ac (fun pp lines =>
    let a := raw_address (ptr_addr pp) delta in
    let v := loaded_integer t k (load_bytes m a (Z.of_nat (size_bytes z))) in
    let out := put d (WInt v) e in
    forall rt hs s base live off,
    frame_encodable cx -> frame_placed cx s -> reused_object cx s m pp base ->
    represents cx live e s -> slot cx (KTmp d) = Some off ->
    address_slot cx s p (ptr_addr pp) ->
    inst_step ge fr m raw = Some (IContinue out (fr_locals fr) m) /\
    exists u, run_flow rt hs lines s = Some (None,u,[]) /\
      scratch_only s u /\ represents cx (live_after cx live d) out u /\
      regs u RAX = v /\ bytes u = write_at S64 (bytes s) (slot_address off s) v).
Proof.
  intros cx e raw ac Lower Locals Site Width Fit.
  refine (stack_reuse_slice sy pl ge md fr m b raw q p (Validate.XLoad t) delta Read ac _
    Lower Locals Site _ _ _).
  - destruct k; reflexivity.
  - unfold raw. cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl.
    destruct k; reflexivity.
  - intros pp i Layout [_ [Q [Evidence [_ [pr [rest Step]]]]]]
      a v out rt hs s base live off E F Obj Rep Dest Ptr.
    exact (reused_load_correct rt hs cx (b_label b) i _ pr rest ge fr live s m p pp base
      q d k t delta z off Step Width Q Evidence Fit Obj Layout E F Rep Dest Ptr).
Qed.

Theorem stack_reused_integer_store sy pl ge md fr m b q p w delta v k z :
  let cx := plan_ctx pl in
  let e := fr_env fr in
  let raw := RawStore w delta v (Tmp q) in
  let ac := AStore w delta v (AtValue (Tmp p)) in
  lower_function sy (fr_fn fr) = Some pl -> locals_sized pl ->
  reuse_site ge md fr m b raw q p ->
  integer_store_size w = Some z -> Semantics.width_value_class w = Some k ->
  Runtime.objects_fit (m_regions m) ->
  stack_reuse sy pl fr b q p ac (fun pp lines =>
    let a := raw_address (ptr_addr pp) delta in
    forall rt hs s base live val,
    frame_encodable cx -> frame_placed cx s -> reused_object cx s m pp base ->
    represents cx live e s -> operand_placed cx v -> operand_live live v ->
    value_x ge e k v = Some (WInt val) -> address_slot cx s p (ptr_addr pp) ->
    let m' := store_bytes m a (Z.of_nat (size_bytes z)) val in
    inst_step ge fr m raw = Some (IContinue e (fr_locals fr) m') /\
    exists u, run_flow rt hs lines s = Some (None,u,[]) /\
      scratch_only s u /\ represents cx live e u /\
      (forall x, bytes s x = m_bytes m x -> bytes u x = m_bytes m' x) /\
      (forall x, bytes u x = write_at z (bytes s) a val x)).
Proof.
  intros cx e raw ac Lower Locals Site Width K Fit.
  refine (stack_reuse_slice sy pl ge md fr m b raw q p (Validate.XWidth w) delta Write ac _
    Lower Locals Site eq_refl _ _).
  - unfold raw. cbn [Fuse.proven_access]. unfold name_eqb. now rewrite term_eqb_refl.
  - intros pp i Layout [_ [Q [Evidence [_ [pr [rest Step]]]]]]
      a rt hs s base live val E F Obj Rep Placed Live Value Ptr m'.
    exact (reused_store_correct rt hs cx (b_label b) i _ pr rest ge fr live s m p pp base
      q w delta v val k z Step Width K Q Evidence Fit Obj Layout E F Rep Placed Live Value Ptr).
Qed.

Theorem stack_reused_pointer_load sy pl ge md fr m b q p d delta :
  let cx := plan_ctx pl in
  let e := fr_env fr in
  let raw := Let d P (RawLoadPointer delta load_effects) [Tmp q] in
  let ac := ALoadPointer d delta load_effects (AtValue (Tmp p)) in
  lower_function sy (fr_fn fr) = Some pl -> locals_sized pl ->
  reuse_site ge md fr m b raw q p -> Runtime.objects_fit (m_regions m) ->
  stack_reuse sy pl fr b q p ac (fun pp lines =>
    let a := raw_address (ptr_addr pp) delta in
    let x := loaded_ptr m a in
    forall rt hs s base off root symbols,
    frame_encodable cx -> frame_placed cx s -> reused_object cx s m pp base ->
    slot cx (KTmp d) = Some off -> slot cx (KLower (KTmp d)) = Some root -> off <> root ->
    pointer_slot cx s p (ptr_addr pp) (addr base) -> 16 <= addr base < 2 ^ 48 ->
    shadow_at s (addr base) a (native_lower symbols (aux_at m a)) ->
    inst_step ge fr m raw = Some (IContinue (put d (WPtr x) e) (fr_locals fr) m) /\
    exists u, run_flow rt hs lines s = Some (None,u,[]) /\
      load_result cx s u d off root x symbols).
Proof.
  intros cx e raw ac Lower Locals Site Fit.
  refine (stack_reuse_slice sy pl ge md fr m b raw q p Validate.XPtr delta Read ac _
    Lower Locals Site eq_refl _ _).
  - unfold raw. cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. reflexivity.
  - intros pp i Layout [_ [Q [Evidence [_ [pr [rest Step]]]]]]
      a x rt hs s base off root symbols E F Obj D R N Ptr Range Shadow.
    exact (reused_pointer_load_correct rt hs cx (b_label b) i _ pr rest ge fr s m p pp base
      q d delta off root symbols Step Q Evidence Fit Obj Layout E F D R N Ptr Range Shadow).
Qed.
