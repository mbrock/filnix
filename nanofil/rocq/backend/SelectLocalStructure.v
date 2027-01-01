(** When a function initializes a local, it clears the payload and
    shadow arrays and writes the shadow address into a [[root]]. The
    allocator gives each local enough space for those writes. The
    [[validator]] puts every declaration in the entry block. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate Dominance.
From Nanofil Require IRNotation.
From Backend Require Import Plan PlanTerm Fuse FrameSlots Abi Layout Regs Located LocatedAllocation
  Amd64Word Amd64Asm Amd64Frame Amd64Survives Amd64StaticUsesLines Amd64EmitFrame
  Amd64LocalAccessLayout Amd64LocalAccessSeparate Amd64Compiled Amd64AuditCompiler
  SelectRep SelectInstall SelectHomes SelectAuxSlot SelectLocalPrefix SelectLocalInit.
From Backend Require Encode Gimso Amd64EmitAllocation Amd64Lowering Amd64AllocatedOffsets Amd64EmitPools
  Amd64AllocatedSpill Amd64AllocatedDestination Amd64LocalAccessSource LocatedSlots LocatedSharedCaps
  SelectAuxLayout SelectPollLayout SelectFrameEncoding SelectInvoke PizlonateProof.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The allocator can redirect a [[temporary]] to another temporary's
    slot. Every target still comes from a pool, so no alias can select
    the root of a local. *)
Local Lemma no_target sy f pl x k : lower_function sy f = Some pl ->
  ~ In (k,KStackAux x) (fr_aliases (pl_frame (entry_plan f pl))).
Proof.
  intro Lower.
  assert (Fresh : forall a, ~ In (a,KStackAux x) (fr_aliases (pl_frame pl))).
  { unfold lower_function,Abi.frame_of in Lower.
    destruct (fused_blocks _ _); [|discriminate]. destruct (signature _ _); [|discriminate].
    destruct (return_protocol _); [|discriminate].
    destruct (temp_storage _ _ _ _) as [[[keys roots] als]|] eqn:S in Lower; [|discriminate].
    destruct (all_some _ _) in Lower; [|discriminate]. destruct (public_object _) in Lower; [|discriminate].
    injection Lower as <-. cbn [pl_frame fr_aliases]. unfold temp_storage in S.
    destruct (setjmp_sites _) in S.
    - destruct (temp_slots _ _ _) in S; [|discriminate]. injection S as <- <- <-.
      intros a H. apply in_flat_map in H as [[n [pool i]] [_ Pair]].
      destruct pool; cbn [fst snd In] in Pair; intuition discriminate.
    - destruct (_ || _) in S; [discriminate|]. injection S as <- <- <-. intros a []. }
  unfold entry_plan,share_param_lowers. destruct (shared_flights f); [apply Fresh|].
  intros H. apply in_map_iff in H as [[src dst] [E I]].
  destruct src; try (injection E as _ ->; now apply (Fresh _ I)).
  destruct src; try (injection E as _ ->; now apply (Fresh _ I)). cbn [fst] in E.
  destruct (find _ _) as [[d q]|] in E; [|injection E as _ ->; now apply (Fresh _ I)].
  destruct (alias_of _ _) as [r|] eqn:A in E; [|injection E as _ ->; now apply (Fresh _ I)].
  destruct (Nat.eqb _ _) in E; [|injection E as _ ->; now apply (Fresh _ I)].
  injection E as _ ->. unfold alias_of in A. destruct (find _ _) as [[a b]|] eqn:F in A; [|discriminate].
  injection A as ->. apply find_some in F as [At _]. exact (Fresh a At).
Qed.

Section Function.
Context (md : Syntax.module) (sy : symbols) (f : func) (pl : plan) (rc : rctx).
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis L : lower_function sy f = Some pl.
Hypothesis C : allocated_context sy f pl = Some rc.
Hypothesis Fits : frame_encodable (rc_cx rc).

Local Lemma stored x n : In (x,n) (local_objects f) ->
  exists obj root, nm_find x (cx_locals (rc_cx rc)) = Some obj /\
    slot (rc_cx rc) (KStackAux x) = Some root /\ ls_size obj = n.
Proof.
  intro I. assert (Planned : local_planned pl x n).
  { split; [exact (Amd64Lowering.validated_locals _ _ _ _ V M L)|].
    split; [now apply (Amd64LocalAccessSource.local_key _ _ _ _ _ L)|].
    intros m K. apply (Amd64LocalAccessSource.local_key _ _ _ _ _ L) in K.
    pose proof (Amd64LocalAccessSource.checked_locals _ _ V M) as Locals.
    unfold valid_locals in Locals. do 2 apply andb_true_iff in Locals as [Locals _].
    pose proof (lookup_rev_unique _ _ _ _ Locals I). pose proof (lookup_rev_unique _ _ _ _ Locals K). congruence. }
  destruct (local_selected_layout _ _ _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C) Planned)
    as (obj & Found & Size & _).
  destruct (SelectAuxLayout.suffix_layout _ _ _ L) as (pre & post & Roots & _).
  assert (Key : In (KStackAux x) (fr_roots (pl_frame (entry_plan f pl)))).
  { rewrite Roots. apply in_or_app. right. apply in_or_app. left. apply in_map_iff. now exists (x,n). }
  exists obj. enough (exists root, slot (rc_cx rc) (KStackAux x) = Some root) as [root Hit] by (exists root; auto).
  unfold allocated_context in C. destruct (number_func_blocks _ _) as [[[tm cm] names] total].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection C as <-.
  cbn [rc_cx]. unfold build_rctx. destruct (fold_left plain_slot _ _) as [[slots locals] used].
  destruct (place_callee_saves _ _ _) as [saves bytes]. set (base := bytes + _ + _).
  pose proof (Amd64AllocatedDestination.root_present _ base slots 0 _ Key) as Present.
  destruct (fold_left (lower_slot _) _ _) as [tab index].
  apply Amd64AllocatedSpill.aliases_present. now left.
Qed.

Local Lemma private_root x d k : slot (rc_cx rc) (KStackAux x) = Some d ->
  slot (rc_cx rc) k = Some d -> k = KStackAux x.
Proof.
  intros Root Other. pose proof (proj1 (SelectAuxLayout.suffix _ _ _ x L)) as Fresh.
  pose proof (Amd64EmitPools.entry_locals _ _ _ _ V M L) as Sized.
  unfold allocated_context in C. destruct (number_func_blocks _ _) as [[[tm cm] names] total].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection C as <-.
  cbn [rc_cx] in Root,Other.
  destruct (Amd64AllocatedOffsets.allocated_offset_source _ _ _ _ _ _ _ Sized Root Other)
    as (src & [<-|Bad] & [Same|Alias]); [exact Same|now elim (no_target _ _ _ x k L)| |]; now elim (Fresh src).
Qed.

(** Both local objects and temporary values must leave the caller's
    saved result address intact. Their aligned words cannot overlap
    that slot unless they start at the same offset. *)
Lemma spare_word d : temporary_slot rc d -> slot (rc_cx rc) KRetbuf <> Some d -> spare rc d = true.
Proof.
  intros [[Range Align] [Thread Saves]] Buffer.
  pose proof (SelectPollLayout.ready _ _ _ _ _ V M L C) as Ready.
  assert (Apart : forall q, q mod 8 = 0 -> d <> q -> SelectHomes.apart d q = true).
  { intros q Q N. unfold SelectHomes.apart. rewrite orb_true_iff,!Z.leb_le.
    pose proof (Z.div_mod d 8 ltac:(lia)). pose proof (Z.div_mod q 8 ltac:(lia)). lia. }
  pose proof (base_bounds _ _ Ready). pose proof (thread_at _ _ Ready) as T.
  unfold spare,slot_test,depth. unfold frame_encodable in Fits.
  rewrite T,!andb_true_iff,!Z.leb_le,Z.eqb_eq,fits_signed_iff.
  change (size_modulus S32 / 2) with 2147483648. split; [split; [split|]|].
  - split; [lia|]. apply Apart; [exact (proj2 (word_bounds _ _ Ready _ _ T))|exact Thread].
  - destruct (slot _ KRetbuf) as [q|] eqn:At; [|reflexivity].
    apply Apart; [exact (proj2 (word_bounds _ _ Ready _ _ At))|congruence].
  - apply forallb_forall. intros [r q] S. cbn [snd]. apply Apart.
    + exact (proj2 (proj1 (save_bounds _ _ Ready _ _ S))).
    + intro E. subst q. exact (Saves r S).
  - apply orb_true_iff. right. unfold SelectHomes.apart. rewrite andb_true_iff,!orb_true_iff,!Z.leb_le. lia.
Qed.

(** The root has a slot key. The words inside the object have none.
    In either case no temporary or scratch slot can name the word. *)
Local Lemma private_word x d : temporary_slot rc d ->
  (forall k, slot (rc_cx rc) k = Some d -> k = KStackAux x) ->
  SelectLocalInit.local_slot rc (allocated_placement f pl rc) d = true.
Proof.
  intros Temp Key.
  unfold SelectLocalInit.local_slot,aux_slot. rewrite !andb_true_iff. split; [split|].
  - apply spare_word; [exact Temp|]. intro At. discriminate (Key _ At).
  - apply forallb_forall. intros [n k] _. cbn [fst snd]. apply andb_true_iff. split.
    + apply negb_true_iff. destruct (same_home _ _) eqn:E; [|reflexivity].
      apply same_home_eq,LocatedSlots.payload_slot in E. discriminate (Key _ E).
    + destruct k; try reflexivity. apply negb_true_iff. destruct (same_home _ _) eqn:E; [|reflexivity].
      apply same_home_eq in E. symmetry in E. apply LocatedSharedCaps.lower_slot_home in E as [_ S].
      discriminate (Key _ S).
  - destruct (slot _ KAux) as [q|] eqn:A; [|reflexivity]. apply negb_true_iff,Z.eqb_neq.
    intro E. subst q. discriminate (Key _ A).
Qed.

(** The allocator puts saved registers below the entire object. Its
    reservation covers the header and both arrays, including padding. *)
Local Lemma inside x obj d : nm_find x (cx_locals (rc_cx rc)) = Some obj ->
  local_top obj + 8 <= d <= ls_aux obj -> d mod 8 = 0 ->
  SelectLocalInit.local_slot rc (allocated_placement f pl rc) d = true.
Proof.
  intros Found Range Align.
  destruct (selected_locals_separate _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C)
    (Amd64Lowering.validated_locals _ _ _ _ V M L)) as [Sep Saved].
  destruct (Sep _ _ Found) as [Bounds [Slots _]].
  assert (Free : forall k, slot (rc_cx rc) k <> Some d).
  { intros k S. specialize (Slots _ _ S). unfold separate_slot in Slots. lia. }
  apply (private_word x); [|intros k S; now elim (Free k)].
  split; [split; [unfold local_bounds in Bounds; unfold local_top in Range; lia|exact Align]|]. split.
  - intros ->. apply (Free KThread). exact (thread_at _ _ (SelectPollLayout.ready _ _ _ _ _ V M L C)).
  - intros r S. specialize (Saved _ _ _ _ Found S). lia.
Qed.

Lemma layout x n : In (x,n) (local_objects f) -> layout_ok f pl rc x n = true.
Proof.
  intro I. destruct (stored _ _ I) as (obj & root & Found & Root & Size).
  pose proof (SelectPollLayout.ready _ _ _ _ _ V M L C) as Ready.
  pose proof (proj1 (selected_locals_separate _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C)
    (Amd64Lowering.validated_locals _ _ _ _ V M L))) as Sep.
  destruct (Sep _ _ Found) as [Bounds [Slots Others]].
  pose proof (Slots _ _ Root) as Own. unfold separate_slot,local_top in Own.
  unfold local_bounds,eight in Bounds. unfold frame_encodable in Fits. pose proof (base_bounds _ _ Ready).
  pose proof (Z.div_mod (ls_payload obj) 16 ltac:(lia)). pose proof (Z.div_mod (ls_padded obj) 16 ltac:(lia)).
  assert (Pad : ls_padded obj mod 8 = 0) by
    (apply Z.mod_divide; [lia|exists (2 * (ls_padded obj / 16)); lia]).
  pose proof (Z.div_mod (ls_padded obj) 8 ltac:(lia)).
  unfold layout_ok,storage. rewrite Found,Root. rewrite !andb_true_iff.
  split; [split; [split; [split; [split|]|]|]|].
  - cbn [immediate_fits]. rewrite !Z.leb_le,!Z.eqb_eq,fits_signed_iff.
    change (size_modulus S32 / 2) with 2147483648. lia.
  - cbn [separate forallb fst snd]. rewrite !andb_true_r,orb_true_iff,!Z.leb_le. lia.
  - apply (inside _ _ _ Found); [unfold local_top; lia|]. apply Z.mod_divide; [lia|].
    exists (2 * (ls_payload obj / 16) + ls_padded obj / 8 + 1). lia.
  - apply (private_word x); [exact (slot_usable _ _ (KStackAux x) _ Ready ltac:(discriminate) Root)|].
    intros k. exact (private_root _ _ k Root).
  - apply forallb_forall. intros i Pos. apply in_seq in Pos. apply andb_true_iff.
    split; apply (inside _ _ _ Found); try (unfold local_top; lia).
    + apply Z.mod_divide; [lia|]. exists (2 * (ls_payload obj / 16) - Z.of_nat i). lia.
    + apply Z.mod_divide; [lia|]. exists (2 * (ls_payload obj / 16) + ls_padded obj / 8 - Z.of_nat i). lia.
  - apply forallb_forall. intros [y m] J. cbn [fst]. apply orb_true_iff.
    destruct (name_eqb x y) eqn:Eq; [now left|]. right. apply name_eqb_false in Eq.
    destruct (stored _ _ J) as (other & r & At & R & _). rewrite At,R.
    destruct (Sep _ _ At) as [B [S _]]. specialize (Others _ _ At (not_eq_sym Eq)).
    specialize (Slots _ _ R). specialize (S _ _ Root).
    assert (Ne : root <> r) by (intro E; subst r; apply Eq; now injection (private_root _ _ _ Root R)).
    pose proof (proj2 (word_bounds _ _ Ready _ _ R)). pose proof (proj2 (word_bounds _ _ Ready _ _ Root)).
    pose proof (Z.div_mod root 8 ltac:(lia)). pose proof (Z.div_mod r 8 ltac:(lia)).
    unfold local_bounds,eight in B. unfold separate_objects,separate_slot,local_top in Others,Slots,S.
    cbn [separate ranges forallb fst snd]. rewrite !andb_true_r,!andb_true_iff,!orb_true_iff,!Z.leb_le. lia.
Qed.

Theorem reduced : locals_ok f pl rc = SelectLocalPrefix.once f.
Proof.
  unfold locals_ok. rewrite <- (andb_true_r (SelectLocalPrefix.once f)) at 2. f_equal.
  apply forallb_forall. intros [x n] I. exact (layout x n I).
Qed.
End Function.

(** The entry block must contain as many declarations as the whole
    function. A call between declarations does not affect the count. *)
Definition ordered f := match fn_blocks f with
  | b :: _ => SelectLocalPrefix.prefix (b_insts b) (List.length (local_objects f))
  | [] => false end.

(** Validation counts declarations by instruction index. Erasing the
    indices gives the same names as collecting declarations by size. *)
Lemma validated_order f : valid_locals f = true -> ordered f = true.
Proof.
  rewrite PizlonateProof.checked_locals_form. unfold PizlonateProof.locals_for,ordered.
  destruct (fn_blocks f) as [|b bs]; [now rewrite andb_false_r|].
  intros Good. apply andb_true_iff in Good as [_ Good]. apply andb_true_iff in Good as [Count _].
  apply Nat.eqb_eq in Count. rewrite <- (length_map fst (PizlonateProof.declares _ _)),
    PizlonateProof.declared_names,length_map in Count.
  unfold SelectLocalPrefix.prefix. rewrite <- Count. apply Nat.leb_refl.
Qed.

(** The [[validator]] rules out jumps back to the entry block,
    including jumps that poll the collector. *)
Lemma entry_order md f : valid md = Some true -> In (IFunc f) md ->
  (SelectInvoke.no_local_objects f || SelectLocalPrefix.once f) = ordered f.
Proof.
  intros V M. pose proof (Amd64EmitAllocation.validated_function _ _ V M) as Good.
  unfold valid_func in Good. unfold SelectInvoke.no_local_objects,SelectLocalPrefix.once,ordered.
  destruct (fn_blocks f) as [|b bs]; [discriminate|].
  destruct (Cfg.block_intervals (b::bs)); [|discriminate].
  do 5 apply andb_true_iff in Good as [Good _]. apply andb_true_iff in Good as [_ Edges].
  destruct (local_objects f) as [|o os]; [now destruct (b_insts b)|].
  cbn [orb]. rewrite <- (andb_true_r (SelectLocalPrefix.prefix _ _)) at 2. f_equal.
  apply forallb_forall. intros block Member. apply forallb_forall. intros t Target.
  apply negb_true_iff,name_eqb_false. intro Eq. apply negb_true_iff in Edges.
  apply Bool.diff_true_false. symmetry. rewrite <- Edges. apply existsb_exists. exists block. split; [exact Member|].
  apply mem_in. unfold succ_labels. rewrite <- Eq. now apply in_map.
Qed.

(** The stack adjustment in the encoded object bounds every offset
    in the [[frame]]. Validation supplies the declaration count. *)
Theorem compiled md code rest obj f pl rc : valid md = Some true ->
  Gimso.compiles_to_amd64 md code -> Encode.encode_lines rest code = inl obj -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  (SelectInvoke.no_local_objects f || locals_ok f pl rc) = ordered f.
Proof.
  intros V Built Enc M L C.
  destruct (SelectFrameEncoding.compiled _ _ _ _ _ V Built Enc M) as (p & r & Low & Ctx & _ & _ & Fits).
  rewrite L in Low. injection Low as <-. rewrite C in Ctx. injection Ctx as <-.
  rewrite (reduced _ _ _ _ _ V M L C Fits). exact (entry_order _ _ V M).
Qed.

(** The function stores a word before it declares its second local.
    Both the validator and the entry check accept this order. *)
Section Interleaved.
Import IRNotation.
Local Open Scope string_scope.
Let f := ir_fn{ "export" "checked"() -> RVoid {
  @"entry": alloca "first" 8; %"q" : A = (CheckLocal (TAtom "first") 0 8 Write 8);
    (RawStore Wl 0 (Const 7) (Tmp (TAtom "q"))); alloca "second" 8 => ret void
} }.
Let md := [IFunc f].
Let sy := module_symbols md.
Let outputs := match force_pieces (module_code_allocated md) with Some os => os | None => [] end.
Let lines := output_lines outputs.
Example interleaved : valid md = Some true /\ Gimso.compiles_to_amd64 md lines /\
  (match Encode.encode_lines false lines with inl _ => true | _ => false end) = true /\
  (match lower_function sy f with
   | Some pl => match allocated_context sy f pl with
     | Some rc => Some (forallb (fun xn => layout_ok f pl rc (fst xn) (snd xn)) (local_objects f),
         SelectInvoke.no_local_objects f || locals_ok f pl rc)
     | None => None end
   | None => None end) = Some (true,true).
Proof.
  split; [vm_compute; reflexivity|]. split.
  - exists outputs. vm_compute. easy.
  - vm_compute. auto.
Qed.
End Interleaved.
