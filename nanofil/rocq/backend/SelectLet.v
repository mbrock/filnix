(** An integer instruction can read a narrower word than the one
    its source defines. We recover the declared class before reading
    the low bits of a register or a spill slot. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate Dominance.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine
  Amd64AllocatedState Amd64AllocatedHome Amd64StaticUsesLines Amd64Survives
  Located LocatedAllocation LocatedNeed LocatedTyped Gimso SelectRep SelectDriver SelectOperands
  Amd64Step Amd64Memory Amd64AuditEffect SelectMoves SelectFragment.
From Backend Require RegsProof LocatedLive LocatedCuts.
Import ListNotations.

Lemma saved_destination sy f pl rc d r : allocated_context sy f pl = Some rc ->
  nm_find d (rc_reg rc) = Some r -> In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc).
Proof.
  pose proof (function_numbered f) as Num. unfold allocated_context. cbn zeta.
  destruct (number_func_blocks _ _) as [[[tm cm] names] count] eqn:N.
  destruct Num as [_ [_ [_ Get]]]. destruct (function_registers _ _ _ _ _) as [rm|] eqn:Alloc; [|discriminate].
  injection 1 as <-. cbn [rc_reg rc_saves]. rewrite build_rctx_regs. unfold rev'. rewrite <- rev_alt.
  intros Reg Saved. destruct (Get rm d r Reg) as (t & _ & At).
  assert (CS : hreg_callee_saved r = true) by (destruct Saved as [<-|[<-|[<-|[<-|[<-|[]]]]]]; reflexivity).
  pose proof (RegsProof.build_rctx_used_callee_saved (entry_plan f pl) (rev names) cm rm t r At CS) as H.
  apply in_map_iff in H as ([s off] & Eq & H). cbn in Eq. subst s. now exists off.
Qed.

Definition scalar_class k := (k = W \/ k = L) \/ (k = Single \/ k = Double).

Lemma scalar_home md f pl rc n k : validated md -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  In (n,k) (function_temps f) -> scalar_class k -> In n (materialized f (allocated_blocks pl)) ->
  match nm_find n (rc_reg rc) with
  | Some r => pm_home (lo_place (layout_of md) f) n = HReg r
  | None => forall off, slot (rc_cx rc) (KTmp n) = Some off -> pm_home (lo_place (layout_of md) f) n = HSlot off end.
Proof.
  intros V M P C D Kind Kept. cbn [layout_of allocated_layout lo_place].
  unfold function_placement. rewrite P,C. cbn [allocated_placement pm_home]. unfold temp_home,has_home.
  assert (Present : existsb (name_eqb n) (materialized f (allocated_blocks pl)) = true).
  { apply existsb_exists. exists n. split; [exact Kept|now apply name_eqb_true]. }
  rewrite Present. destruct (lookup n (function_temps f)) as [t|] eqn:E.
  - destruct (lookup_some_in _ _ _ _ E) as (x & Eq & I). apply name_eqb_true in Eq. subst x.
    pose proof (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M) I D) as ->.
    destruct Kind as [[->| ->]|[->| ->]]; cbn [key_pm_loc]; destruct (nm_find _ _);
      try reflexivity; intros off ->; reflexivity.
  - cbn [key_pm_loc]. destruct (nm_find _ _); [reflexivity|intros off ->; reflexivity].
Qed.

(** A word operand may name a long temporary. The validator rejects
    the reverse conversion and all pointer and proof operands. *)
Definition readable_as t k := (t = W /\ k = W) \/ (t = L /\ (k = W \/ k = L)) \/
  (t = Single /\ k = Single) \/ (t = Double /\ k = Double).

Lemma scalar_use f n k : scalar_class k -> valid_use (temp_defs f) k (Tmp n) = true ->
  exists t, In (n,t) (function_temps f) /\ readable_as t k.
Proof.
  intros Kind. unfold valid_use. destruct (lookup _ _) as [t|] eqn:E; [|discriminate].
  intro Ok. exists t. split; [|unfold readable_as; destruct Kind as [[->| ->]|[->| ->]]; destruct t; try discriminate; auto 6].
  destruct (lookup_some_in _ _ _ _ E) as (x & Eq & I). apply name_eqb_true in Eq. subst x.
  unfold temp_defs in I. unfold function_temps,body_params. destruct (variadic_func f); [|exact I].
  rewrite map_app, <- app_assoc. apply in_app_iff in I. repeat rewrite in_app_iff. tauto.
Qed.

Lemma integer_use f n k : (k = W \/ k = L) -> valid_use (temp_defs f) k (Tmp n) = true ->
  exists t, In (n,t) (function_temps f) /\ readable_as t k.
Proof. intro K. exact (scalar_use f n k (or_introl K)). Qed.

(** Comparisons read both inputs at the comparison width. Extensions
    always start from a W operand, even when their result is long. *)
Definition operand_class o k := match op_arg_classes o k with Some (t::_) => t | _ => k end.
Definition integer_size k := match k with W | Single => S32 | _ => S64 end.

Definition integer_args md d k o args := forall f, valid_inst md (temp_defs f) (Let d k o args) = true ->
  forall n, In (Tmp n) args -> exists t, In (n,t) (function_temps f) /\ readable_as t (operand_class o k).

Definition has_location rc n := match nm_find n (rc_reg rc) with
  | Some _ => true | None => match slot (rc_cx rc) (KTmp n) with Some _ => true | None => false end end.

Local Open Scope Z_scope.

Definition slot_access rc c s m u off z need :=
  let addr := get_reg S64 RBP u - off in
  (within c s /\ slot_ok rc s u off) /\ at_slot s off = addr /\
  effective_address (mkAddress RBP (-off)) u = addr /\ accessible z addr u = true /\
  FileCall.owned c m u addr (operand_size z) need.

Lemma slot_accessible rc c s m u off z need : within c s -> slot_ok rc s u off ->
  get_reg S64 RBP u = stack s - 8 -> slot_access rc c s m u off z need.
Proof.
  intros [Upper Lower] Slot BP. unfold slot_access. rewrite (slot_pointer _ _ _ _ Slot BP),BP. split; [now split|].
  split; [reflexivity|]. split; [reflexivity|]. split.
  - eapply all_mapped_prefix; [|exact (slot_backed _ _ _ _ Slot)]. destruct z; cbn; lia.
  - left. pose proof (slot_limit _ _ _ _ Slot). unfold stack_slack. unfold at_slot in *. split; [lia|]. pose proof (slot_range _ _ _ _ Slot).
    assert (operand_size z <= 8) by (destruct z; vm_compute; discriminate). lia.
Qed.

(** Moving an operand through a scratch register leaves the spill
    address and its mapping intact. The frame bounds alone justify
    the access, independently of what the slot contains. *)
Lemma slot_access_after rc c s m u v off z need : slot_access rc c s m u off z need ->
  bytes v = bytes u -> mapped v = mapped u -> get_reg S64 RBP v = get_reg S64 RBP u ->
  slot_access rc c s m v off z need.
Proof.
  intros [[Bounds Slot] [Addr _]] _ Map BP. apply slot_accessible; [exact Bounds| |].
  - destruct Slot. constructor; try assumption. unfold accessible. now rewrite Map.
  - unfold at_slot in Addr. lia.
Qed.

Definition integer_destination pm rc c s m u d := match nm_find d (rc_reg rc) with
  | Some r => pm_home pm d = HReg r /\ (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc))
  | None => exists off, slot (rc_cx rc) (KTmp d) = Some off /\ pm_home pm d = HSlot off /\
      slot_access rc c s m u off S64 Write end.

Definition integer_input ge pm rc c s m st u n k :=
  let z := integer_size k in let value := value_x ge (view pm st) k (Tmp n) in
  match nm_find n (rc_reg rc) with
  | Some r => value = Some (WInt (get_reg z (home_register r) u))
  | None => exists off, slot (rc_cx rc) (KTmp n) = Some off /\ pm_home pm n = HSlot off /\
      slot_access rc c s m u off z Read /\ value = Some (WInt (read_at z (bytes u) (get_reg S64 RBP u - off))) end.

Definition free_slots pm rc s u := forall n t off, In (n,t) (pm_temps pm) -> pm_home pm n = HSlot off ->
  slot_ok rc s u off.

(** A shift reads its count at class W even when it shifts a long.
    Pairing the arguments with their classes also handles a temporary
    that appears at both widths in one instruction. *)
Definition typed_use o k args n t := exists classes, op_arg_classes o k = Some classes /\
  In (Tmp n,t) (combine args classes) /\ scalar_class t.

Lemma typed_arg md f d k o args n t : scalar_class k ->
  valid_inst md (temp_defs f) (Let d k o args) = true -> typed_use o k args n t ->
  In (Tmp n) args /\ exists j, In (n,j) (function_temps f) /\ readable_as j t.
Proof.
  intros Width Valid (classes & Classes & Pair & Kind).
  assert (Uses : forallb (fun ca => valid_use (temp_defs f) (fst ca) (snd ca)) (combine classes args) = true).
  { destruct Width as [[->| ->]|[->| ->]]; cbn [valid_inst] in Valid; rewrite Classes in Valid;
      apply andb_true_iff in Valid as [_ V]; now apply andb_true_iff in V as [_ V']. }
  clear -Pair Kind Uses. revert classes Pair Uses. induction args as [|v vs IH]; intros [|j js] Pair Uses; try contradiction.
  cbn [combine forallb fst snd] in Uses. apply andb_true_iff in Uses as [First Rest].
  destruct Pair as [Eq|More].
  - injection Eq as -> ->. split; [now left|now apply scalar_use].
  - destruct (IH js More Rest) as [Use Bound]. split; [now right|exact Bound].
Qed.

Lemma scalar_read pm st n t v x : scalar_class t -> read_temp pm st n t = Some v ->
  encodes (st (pm_home pm n)) x -> v = WInt (integer_bits t x).
Proof.
  intros [K|[->| ->]]; [exact (integer_read _ _ _ _ _ _ K)| |];
    unfold read_temp; destruct (st _) as [[i| |]|i|]; try discriminate;
    cbn [encodes integer_bits]; intros [= <-] E; try contradiction; now rewrite E.
Qed.

Lemma read_home md f pl rc st locals cs b i rest j m fuel c s u eb idx n t ge k :
  let l := mkLConfig (mkLFrame f st locals None (Exec b (i::rest) j)) cs m fuel in
  let pm := lo_place (layout_of md) f in
  validated md -> plain_module md -> no_dropped_reads md -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PInst (FPlain i))) (eb_insts eb) ->
  In n (inst_uses i) -> In (n,t) (function_temps f) -> readable_as t k ->
  within c s -> active md s l u -> located_operands (layout_of md) l ->
  has_location rc n = true -> (nm_find n (rc_reg rc) = None -> free_slots pm rc s u) -> integer_input ge pm rc c s m st u n k.
Proof.
  intros l pm V Plain Keep M P C Block Inst Use Def Compatible Bounds (p & ctx & Plan & Context & Body) Reads Loc Free.
  assert (Kind : scalar_class t) by (unfold scalar_class; unfold readable_as in Compatible; tauto).
  pose proof (operand_materialized _ _ _ _ _ _ _ _ _ Plain Keep M P C Block Inst Use Def
    ltac:(destruct Kind as [[->| ->]|[->| ->]]; reflexivity)) as Kept.
  pose proof (scalar_home _ _ _ _ _ _ V M P C Def Kind Kept) as Home.
  assert (Member : In (n,t) (pm_temps pm)) by (unfold pm,layout_of; rewrite allocated_inventory; exact Def).
  destruct (Reads n t Use Member) as (v & Lookup & Read & _).
  change (read_temp pm st n t = Some v) in Read. fold pm in Home.
  unfold integer_input,has_location in *. destruct (nm_find n (rc_reg rc)) as [r|] eqn:Reg.
  2: { destruct (slot _ _) as [off|] eqn:At; [|discriminate]. specialize (Home off eq_refl).
    exists off. split; [reflexivity|]. split; [exact Home|].
    change (lower_function (module_symbols md) f = Some p) in Plan. rewrite P in Plan. injection Plan as <-.
    change (allocated_context (module_symbols md) f pl = Some ctx) in Context. rewrite C in Context. injection Context as <-.
    pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
    split; [apply slot_accessible; [exact Bounds|exact (Free eq_refl n t off Member Home)|exact BP]|].
    pose proof (body_homes _ _ _ _ _ Body n t (HSlot off) Member (or_introl (eq_sym Home))) as (_ & _ & _ & Bits).
    change (encodes (st (HSlot off)) (contents s u off)) in Bits. rewrite <- Home in Bits.
    pose proof (scalar_read _ _ _ _ _ _ Kind Read Bits) as Eq. subst v.
    change (lookup n (view pm st) = Some (WInt (integer_bits t (contents s u off)))) in Lookup.
    unfold value_x. rewrite Lookup,BP. unfold contents,at_slot.
    rewrite (read_at_narrower (integer_size k) S64) by (destruct k; cbn; lia).
    destruct Compatible as [[-> ->]|[[-> [->| ->]]|[[-> ->]|[-> ->]]]]; try reflexivity.
    set (x := read_at S64 (bytes u) (stack s - 8 - off)).
    change (Some (WInt (wrap S32 (wrap S32 x))) = Some (WInt (wrap S32 x))). now rewrite wrap_wrap. }
  pose proof (body_homes _ _ _ _ _ Body n t (HReg r) Member (or_introl (eq_sym Home))) as [_ Bits].
  change (encodes (st (HReg r)) (get_reg S64 (home_register r) u)) in Bits.
  rewrite <- Home in Bits. pose proof (scalar_read _ _ _ _ _ _ Kind Read Bits) as Eq. subst v.
  change (lookup n (view pm st) = Some (WInt (integer_bits t (get_reg S64 (home_register r) u)))) in Lookup.
  unfold value_x. rewrite Lookup. set (x := regs u (home_register r)).
  destruct Compatible as [[-> ->]|[[-> [->| ->]]|[[-> ->]|[-> ->]]]].
  - change (Some (WInt (wrap S32 (wrap S32 (wrap S64 x)))) = Some (WInt (wrap S32 x))).
    rewrite wrap_wrap, wrap_narrower by (cbn; lia). reflexivity.
  - exact (f_equal (fun z => Some (WInt z)) (wrap_narrower S32 S64 x ltac:(cbn; lia))).
  - exact (f_equal (fun z => Some (WInt z)) (wrap_wrap S64 x)).
  - exact (f_equal (fun z => Some (WInt z)) (wrap_narrower S32 S64 x ltac:(cbn; lia))).
  - exact (f_equal (fun z => Some (WInt z)) (wrap_wrap S64 x)).
Qed.
