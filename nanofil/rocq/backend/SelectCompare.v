(** An integer comparison first sets flags, then writes one byte of
    RAX. The last move clears the rest of the result register. The
    inputs can share the result register because the comparison reads
    them before either write. *)

From Stdlib Require Import List String ZArith Relations Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine
  Amd64Step Amd64Memory Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AllocatedHome Amd64StaticUsesLines Amd64ProcedureLoop Amd64File Located
  LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectMoves SelectFlight SelectDriver
  Amd64AuditCompiler Amd64Compiled SelectLayout SelectInv SelectLet SelectWindows Fuse LocatedTyped LocatedNeed Amd64Survives.
From Backend Require Import SelectRouting SelectLetRoute.
From Backend Require RegsProof LocatedCuts LocatedLive Amd64EmitFusion.
From Nanofil Require Validate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The difference of two words can wrap at most once. The zero flag
    tests equality even when the mathematical difference is negative. *)
Section CallerMode.
Context {allow_locals : bool}.

Lemma difference z d : - size_modulus z < d < size_modulus z ->
  wrap z d = if d <? 0 then d + size_modulus z else d.
Proof.
  intro Bound. destruct (d <? 0) eqn:E.
  - apply Z.ltb_lt in E. rewrite <- (wrap_add_modulus z d 1), Z.mul_1_l. apply wrap_small. lia.
  - apply Z.ltb_ge in E. apply wrap_small. lia.
Qed.

(** When subtraction overflows, the sign bit points in the wrong
    direction. The signed condition reverses it exactly in that case. *)
Lemma signed_less z x y :
  xorb (sign_bit z (wrap z (x-y))) (negb (fits_signed z (signed_at z x - signed_at z y))) =
  (signed_at z x <? signed_at z y).
Proof.
  pose proof (signed_at_range z x). pose proof (signed_at_range z y).
  pose proof (size_modulus_half z).
  replace (wrap z (x-y)) with (wrap z (signed_at z x - signed_at z y)).
  2: { rewrite <- wrap_sub_l, <- wrap_sub_r, !wrap_signed_at, wrap_sub_l, wrap_sub_r. reflexivity. }
  unfold sign_bit, fits_signed. rewrite wrap_wrap, difference by lia.
  destruct (signed_at z x - signed_at z y <? 0) eqn:E;
    repeat match goal with
    | |- context [ ?a <=? ?b ] => destruct (Z.leb_spec a b)
    | |- context [ ?a <? ?b ] => destruct (Z.ltb_spec a b)
    end; try reflexivity; apply Z.ltb_lt in E || apply Z.ltb_ge in E; lia.
Qed.

Definition test_for (c : cond) := match c with
  | Eq => CondE | Ne => CondNE | Ult => CondB | Ule => CondBE | Ugt => CondA | Uge => CondAE
  | Slt => CondL | Sle => CondLE | Sgt => CondG | Sge => CondGE | _ => CondE end.

Definition int_class (half : bool) := if half then W else L.

Lemma compare_bit half cc suffix x y h u :
  let z := width half in
  cond_code cc = Some suffix -> 0 <= x < size_modulus z -> 0 <= y < size_modulus z ->
  cond_bit cc (int_class half) x y = Some (if condition_holds (test_for cc)
    (flags (set_flags h (binary_flags BCmp z x y) u)) then 1 else 0).
Proof.
  intros z Code X Y.
  assert (Zero : (wrap z (x-y) =? 0) = (x =? y)).
  { rewrite difference by lia. destruct (Z.ltb_spec (x-y) 0);
      apply Bool.eq_true_iff_eq; rewrite !Z.eqb_eq; lia. }
  assert (Signed : forall a, signed (int_class half) a = Some (signed_at z a)) by (destruct half; reflexivity).
  assert (Same : (x =? y) = (signed_at z x =? signed_at z y)).
  { apply Bool.eq_true_iff_eq. rewrite !Z.eqb_eq. split; [congruence|].
    intro Eq. apply (f_equal (wrap z)) in Eq. now rewrite !wrap_signed_at, (wrap_small _ _ X), (wrap_small _ _ Y) in Eq. }
  destruct cc; try discriminate; cbn [test_for cond_bit condition_holds flags set_flags binary_flags arith_flags binary_value];
    rewrite ?Signed, ?Zero, ?signed_less; try reflexivity;
    try rewrite Same; cbn -[signed_at Z.ltb Z.leb Z.eqb];
    repeat match goal with
    | |- context [ ?a =? ?b ] => destruct (Z.eqb_spec a b)
    | |- context [ ?a <=? ?b ] => destruct (Z.leb_spec a b)
    | |- context [ ?a <? ?b ] => destruct (Z.ltb_spec a b)
    end; reflexivity || lia.
Qed.

(** ## Register instructions

    Register instructions leave the caller's stack and mappings alone.
    A comparison and an extension both finish by writing a single
    register, even if the source and destination names share a home. *)
Section Register.
Context {rt code} (a : addresses rt code).

Definition register_line line (effect : havoc -> machine -> machine) :=
  (forall c lo l u, permitted FileCall.owned a lo c l u line) /\
  forall h pc u, file_step a h pc line u = Some (Go (S pc),effect h u) /\ mapped (effect h u) = mapped u.

Lemma ordinary_register line i effect : local_call code line = None -> extra_decode line = None ->
  is_ret line = false -> helper_form line = line -> audit_decode line = Some (Ordinary i) ->
  (forall u, attempted (Basic (Ordinary i)) u = None) ->
  (forall h u, Amd64Step.step h i u = Amd64Step.Next (effect h u)) ->
  (forall h u, mapped (effect h u) = mapped u) -> register_line line effect.
Proof.
  intros Call Extra Ret Normal Decode Access Step Map. split.
  - intros c lo l u. exists (Basic (Ordinary i)). split.
    + unfold file_decode. now rewrite Call, Extra, Normal, Decode.
    + intros p n need Touch. rewrite file_attempted_basic, Access in Touch. discriminate.
  - intros h pc u. split; [|apply Map]. unfold file_step. rewrite Call, Extra, Ret, Normal.
    rewrite (audit_decode_sound _ _ _ _ _ Decode). cbn [audit_step]. now rewrite Step.
Qed.

End Register.

Definition cursor f st locals cs b rest j m fuel :=
  mkLConfig (mkLFrame f st locals None (Exec b rest j)) cs m fuel.

Definition after_let f locals cs b rest j m fuel (dst : option SelectFragment.target) l :=
  dst = None /\ exists st, l = cursor f st locals cs b rest j m fuel.

Lemma scalar_result_step md ge f st locals cs b locs rest j m fuel d k o args x st' m' :
  let lo := layout_of md in let pm := lo_place lo f in
  let i := Let d k o args in let l := cursor f st locals cs b (i :: locs ++ rest) j m fuel in
  m_regions m' = m_regions m -> prepared_insts locs = [] ->
  scalar_class k -> In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  changes st st' (pm_home pm d) -> st' (pm_home pm d) = integer_cell k x ->
  inst_step ge (frame_of lo (lc_frame l)) m i =
    Some (IContinue (put d (WInt x) (view pm st)) locals m') ->
  local_path ge lo [] l (cursor f st' locals cs b rest j m' fuel).
Proof.
  intros lo pm i l Regions Skip Width Member Unique Other Cell Eval.
  eapply rt_trans; [|exact (local_locations ge lo [] f st' locals cs b locs rest j m' fuel Skip)].
    eapply scalar_local with (d:=d) (k:=k); [|reflexivity|exact Regions|reflexivity|exact Unique|destruct Width as [[->| ->]|[->| ->]]; discriminate].
    eapply lstep_local with (s0:=st) (s1:=st) (s2:=st')
      (c':=mkConfig (Semantics.mkFrame f (put d (WInt x) (view pm st)) locals None (Exec b (locs ++ rest) j))
        (callers_of lo cs) m' fuel); try apply loses_same; try reflexivity.
    + apply step_next. cbn [Semantics.step config_of with_store c_frame frame_of fr_at fr_doomed c_mem
        lc_frame lc_mem lf_at lf_doomed]. unfold l, cursor in Eval. cbn [lc_frame] in Eval.
      match goal with |- context [inst_step ge ?fr ?mem ?op] =>
        change (inst_step ge fr mem op = Some (IContinue (put d (WInt x) (view pm st)) locals m')) in Eval end.
      rewrite Eval. destruct Width as [[->| ->]|[->| ->]]; reflexivity.
    + change (writes pm [d] (view pm st) (put d (WInt x) (view pm st)) st st'). split.
      * intros n t InT Write. rewrite lookup_put_name in *.
        destruct (name_eqb n d) eqn:Eq.
        -- apply name_eqb_true in Eq. subst n. rewrite (Unique t InT).
           destruct Width as [[->| ->]|[->| ->]]; unfold read_temp; now rewrite Cell.
        -- apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
      * intros h Free. apply Other. intro Alias.
        exact (Free d k Member (or_introl (or_introl eq_refl)) (or_introl Alias)).
Qed.

Definition result_step md ge f st locals cs b locs rest j m fuel d k o args x st' Skip (K : k = W \/ k = L) :=
  scalar_result_step md ge f st locals cs b locs rest j m fuel d k o args x st' m eq_refl Skip (or_introl K).

Lemma write_result md entry ge f pl rc st locals cs b locs rest j m fuel d k o args u v r x :
  let sy := Abi.module_symbols md in let lo := layout_of md in let pm := lo_place lo f in
  let i := Let d k o args in let l := cursor f st locals cs b (i :: locs ++ rest) j m fuel in
  prepared_insts locs = [] ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  (k = W \/ k = L) -> In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  pm_home pm d = HReg r -> (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc)) ->
  active md entry l u -> bytes v = bytes u -> mapped v = mapped u ->
  (forall s, body pm rc s st u -> body pm rc s st v) ->
  wrap (integer_size k) x = x -> inst_step ge (frame_of lo (lc_frame l)) m i =
    Some (IContinue (put d (WInt x) (view pm st)) locals m) ->
  exists next, lreachable ge lo l next /\ (after_let f locals cs b rest j m fuel None next /\
    active md entry next (set_reg S64 (home_register r) x v)) /\
    private_step ge lo entry l u next (set_reg S64 (home_register r) x v).
Proof.
  intros sy lo pm i l Skip Plan Context Width Member Unique Home Saved Rep Bytes Map Preserve Range Eval.
  destruct (replace_cell st (pm_home pm d) (integer_cell k x)) as (st' & Other & Cell).
  pose proof (result_step md ge f st locals cs b locs rest j m fuel d k o args x st' Skip Width Member Unique Other Cell Eval) as Path.
  exists (cursor f st' locals cs b rest j m fuel). split.
  - exact (local_run _ _ _ _ _ Path).
  - rewrite Home in Other,Cell. split.
    2: { split; [|exists []; split; [exact Path|split; [|apply fixed_slots; exact Bytes]]].
         2: { split; [reflexivity|]. split; [symmetry; exact (skip_declarations _ rest Skip)|apply unchanged_words; exact Bytes]. }
         split; [reflexivity|]. split; [reflexivity|]. split; [exact (integer_inherits _ _ _ _ _ Other Cell)|].
         split; [exact Map|]. split; [reflexivity|intros p _; exact (f_equal (fun b => b p) Bytes)]. }
    split; [split; [reflexivity|now exists st']|].
    assert (Update : forall s, active md s l u -> active md s (cursor f st' locals cs b rest j m fuel)
      (set_reg S64 (home_register r) x v)).
    { intros s (p & ctx & P & C & Body).
      change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
      change (allocated_context sy f pl = Some ctx) in C. rewrite Context in C. injection C as <-.
      exists pl,rc. split; [exact Plan|]. split; [exact Context|].
      refine (register_write pm rc s st v st' r x (Preserve s Body) Other _ Saved).
      rewrite Cell. apply integer_write; destruct Width as [->| ->]; exact Range. }
    now apply Update.
Qed.

(** Saving a 32-bit result writes eight bytes and clears the high half.
    We check that all eight bytes fit in the result slot and leave the
    saved frame intact. *)
Lemma write_slot_result md c entry ge f pl rc st locals cs b locs rest j m fuel d k o args u v off x :
  let sy := Abi.module_symbols md in let lo := layout_of md in let pm := lo_place lo f in
  let i := Let d k o args in let l := cursor f st locals cs b (i :: locs ++ rest) j m fuel in
  prepared_insts locs = [] ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  scalar_class k -> In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  pm_home pm d = HSlot off -> slot_access rc c entry m u off S64 Write ->
  active md entry l u -> bytes v = bytes u -> mapped v = mapped u ->
  (forall s, body pm rc s st u -> body pm rc s st v) ->
  wrap (integer_size k) x = x -> inst_step ge (frame_of lo (lc_frame l)) m i =
    Some (IContinue (put d (WInt x) (view pm st)) locals m) ->
  let final := set_bytes (write_at S64 (bytes v) (get_reg S64 RBP u - off) x) v in
  exists next, lreachable ge lo l next /\ (after_let f locals cs b rest j m fuel None next /\
    active md entry next final) /\ private_step ge lo entry l u next final.
Proof.
  intros sy lo pm i l Skip Plan Context Width Member Unique Home ([_ Slot] & Address & _) Rep Bytes Map Preserve Range Eval.
  destruct Rep as (p & ctx & P & C & Body).
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some ctx) in C. rewrite Context in C. injection C as <-.
  destruct (replace_cell st (pm_home pm d) (integer_cell k x)) as (st' & Other & Cell).
  pose proof (scalar_result_step md ge f st locals cs b locs rest j m fuel d k o args x st' m eq_refl Skip Width Member Unique Other Cell Eval) as Path.
  rewrite <- Address. exists (cursor f st' locals cs b rest j m fuel). split.
  - exact (local_run _ _ _ _ _ Path).
  - rewrite Home in Other,Cell. split.
    2: { split; [|exists []; split; [exact Path|split]].
         3: { eapply spilled_slots; [exact Bytes|exact (slot_align _ _ _ _ Slot)|exact Cell|].
              exists d. exact (conj Member Home). }
         2: { split; [reflexivity|]. split; [symmetry; exact (skip_declarations _ rest Skip)|].
              eapply spill_words; [exact Bytes|exact (slot_align _ _ _ _ Slot)|exact Member|exact Home]. }
         split; [reflexivity|]. split; [reflexivity|]. split; [exact (integer_inherits _ _ _ _ _ Other Cell)|].
         split; [exact Map|]. split; [reflexivity|]. intros p Outside. cbn [set_bytes bytes mapped]. rewrite Bytes.
         exact (private_slot _ _ _ _ x Slot (body_frame _ _ _ _ _ Body) p Outside). }
    split; [split; [reflexivity|now exists st']|].
    exists pl,rc. split; [exact Plan|]. split; [exact Context|].
    refine (spill pm rc _ st v st' off x (Preserve _ Body) Other _ (slot_range _ _ _ _ Slot)
      (slot_align _ _ _ _ Slot) (slot_clear _ _ _ _ Slot)). rewrite Cell. apply integer_write.
    destruct Width as [[->| ->]|[->| ->]]; try exact Range.
    pose proof (wrap_range S32 x) as Small. change (wrap S32 x = x) in Range.
    rewrite Range in Small. apply wrap_small. cbn in Small |- *. lia.
Qed.

(** ## Direct comparisons

    The second operand can be a register or an immediate that fits
    the instruction. The emitter rewrites an immediate to its signed
    spelling, which preserves the bits that the processor compares. *)
Definition rhs rc half y := match y with
  | Tmp n => option_map (fun r => (reg (hreg_at r half), SReg (home_register r))) (nm_find n (rc_reg rc))
  | Const n => option_map (fun iv => (imm iv, SImm iv)) (integer_immediate half n)
  | Global _ => None end.

Definition let_family (accept : rctx -> name -> class -> op -> list value -> bool) x := match action x with
  | Instruction _ _ _ (EPlain _ (PInst (FPlain (Let d k o args)))) => accept (context x) d k o args
  | _ => false end.

Definition compare_ok rc d out o args := match out,o,args with
  | W,Cmp cc k,[Tmp n;y] =>
    match (match k with W => Some true | L => Some false | _ => None end),
      cond_code cc, nm_find n (rc_reg rc), nm_find d (rc_reg rc) with
    | Some half, Some _, Some _, Some _ =>
      match rhs rc half y with Some _ => true | _ => false end
    | _, _, _, _ => false end
  | _,_,_ => false end.

Definition fam_compare := let_family compare_ok.

Lemma direct_rhs rc half y op src ge e u : rhs rc half y = Some (op,src) ->
  (forall n, y = Tmp n -> forall r, nm_find n (rc_reg rc) = Some r ->
    value_x ge e (int_class half) (Tmp n) = Some (WInt (get_reg (width half) (home_register r) u))) ->
  direct_src_operand rc half y = Some op /\
  value_x ge e (int_class half) y = Some (WInt (source_value (width half) src u)) /\
  forall r, audit_decode (ins "cmp" (class_suffix half) [op;reg (hreg_at r half)]) =
    Some (Ordinary (IBinary BCmp (width half) src (home_register r))).
Proof.
  unfold rhs, direct_src_operand. destruct y as [n|n|]; try discriminate.
  - destruct (nm_find n (rc_reg rc)) as [q|] eqn:Find; [|discriminate].
    intros Eq Input. injection Eq as <- <-. split; [reflexivity|]. split.
    + exact (Input n eq_refl q Find).
    + intro r. destruct half,q,r; reflexivity.
  - destruct (integer_immediate half n) as [iv|] eqn:Find; [|discriminate].
    intros Eq _. injection Eq as <- <-. split; [reflexivity|]. split.
    + pose proof (RegsProof.imm32_congruent half n iv Find) as Same.
      destruct half; symmetry; exact (f_equal (fun x => Some (WInt x)) Same).
    + assert (Fits : immediate_fits (width half) iv = true).
      { destruct half; unfold integer_immediate in Find.
        - injection Find as <-. cbn [width immediate_fits].
          pose proof (Z.mod_pos_bound (n + two31) two32 ltac:(unfold two32; lia)).
          rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. cbn [size_modulus]. unfold two31,two32 in *. cbn. lia.
        - destruct ((_ <=? _) && (_ <=? _)) eqn:Bounds; [|discriminate].
          injection Find as <-. apply fits_signed_iff. rewrite andb_true_iff, !Z.leb_le in Bounds.
          cbn. unfold two31 in Bounds. lia. }
      intro r. destruct half,r; unfold width in Fits; lazy -[immediate_fits]; now rewrite Fits.
Qed.

Definition flag_bit cc u := if condition_holds (test_for cc) (flags u) then 1 else 0.

Lemma low_byte pm rc s st u bit : body pm rc s st u ->
  body pm rc s st (set_reg S8 RAX bit u).
Proof.
  intro Body. replace (set_reg S8 RAX bit u) with
    (set_reg S64 RAX (merge_reg S8 (regs u RAX) bit) u).
  - apply scratch_body; auto.
  - unfold set_reg at 1. change (merge_reg S64 _ (merge_reg S8 (regs u RAX) bit)) with
      (wrap S64 (merge_reg S8 (regs u RAX) bit)).
    rewrite wrap_small by apply merge_reg_range. reflexivity.
Qed.

Theorem compare_register {result : FileCall.exit_contract} md c entry {rt code} (a : addresses rt code) ge pl rc idx f st locals cs b locs rest j m fuel
    d half cc suffix n y u left dest op src :
  let sy := Abi.module_symbols md in let lo := layout_of md in let pm := lo_place lo f in
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  prepared_insts locs = [] -> cond_code cc = Some suffix -> nm_find n (rc_reg rc) = Some left -> rhs rc half y = Some (op,src) ->
  nm_find d (rc_reg rc) = Some dest -> In (d,W) (pm_temps pm) ->
  (forall t, In (d,t) (pm_temps pm) -> t = W) -> pm_home pm d = HReg dest ->
  (In dest callee_saved_hregs -> exists off, In (dest,off) (rc_saves rc)) ->
  (forall t, In (Tmp t) [Tmp n;y] -> forall r, nm_find t (rc_reg rc) = Some r ->
    value_x ge (view pm st) (int_class half) (Tmp t) = Some (WInt (get_reg (width half) (home_register r) u))) ->
  let i := Let d W (Cmp cc (int_class half)) [Tmp n;y] in
  let lines := reinst_lines rc b (EPlain idx (PInst (FPlain i))) in
  lines <> [] /\ private_impl result md c entry a ge lo lines
    (cursor f st locals cs b (i::locs ++ rest) j m fuel) u (after_let f locals cs b rest j m fuel).
Proof.
  intros sy lo pm Plan Context Skip Code Left Right Dest Member Unique Home Saved Input i lines.
  destruct (direct_rhs rc half y op src ge (view pm st) u Right
    (fun t Eq => Input t (or_intror (or_introl Eq)))) as (Direct & Y & Decode).
  set (cmp := ins "cmp" (class_suffix half) [op;reg (hreg_at left half)]).
  set (setbit := ins0 ("set" ++ suffix)%string [reg "al"]).
  set (extend := ins "movzb" "l" [reg "al";reg (hreg32 dest)]).
  assert (Lines : lines = [cmp;setbit;extend]).
  { unfold lines,i,int_class,cmp,setbit,extend. destruct half; unfold reinst_lines,rpinst_lines,rlet_lines;
      rewrite Dest; cbn [x87_op float_compute sse_class rint_op_into class_half]; rewrite Code;
      cbn [rcompare_flags]; rewrite Left; unfold rcompare_with_reg; rewrite Direct; reflexivity. }
  set (z := width half).
  set (compare := fun h v => set_flags h (binary_flags BCmp z (get_reg z (home_register left) v) (source_value z src v)) v).
  assert (CmpLine : register_line a cmp compare).
  { apply ordinary_register with (i:=IBinary BCmp z src (home_register left)); try reflexivity.
    - destruct op,half; reflexivity.
    - apply Decode. }
  assert (SetLine : register_line a setbit (fun _ v => set_reg S8 RAX (flag_bit cc v) v)).
  { apply ordinary_register with (i:=ISet (test_for cc) RAX); try reflexivity;
      destruct cc; try discriminate; injection Code as <-; reflexivity. }
  assert (Move : register_line a extend (fun _ v => set_reg S32 (home_register dest) (get_reg S8 RAX v) v)).
  { apply ordinary_register with (i:=IMovzx S8 S32 RAX (home_register dest)); try reflexivity.
    destruct dest; reflexivity. }
  rewrite Lines. split; [discriminate|].
  - intros _ Rep post pc _. split; [apply CmpLine|]. intro h. rewrite (proj1 (proj2 CmpLine h pc u)).
    eexists. split; [apply rt_refl|]. left. split; [reflexivity|]. split; [apply SetLine|].
    intro h'. rewrite (proj1 (proj2 SetLine h' (S pc) (compare h u))).
    eexists. split; [apply rt_refl|]. left. split; [reflexivity|]. split; [apply Move|].
    set (bit := flag_bit cc (compare h u)). set (v := set_reg S8 RAX bit (compare h u)).
    intro h''. rewrite (proj1 (proj2 Move h'' (S (S pc)) v)).
    assert (Small : 0 <= bit <= 1) by (unfold bit,flag_bit; destruct (condition_holds _ _); lia).
    assert (Finish : set_reg S32 (home_register dest) (get_reg S8 RAX v) v = set_reg S64 (home_register dest) bit v).
    { unfold v. rewrite get_set_reg_same by easy. unfold set_reg. cbn [merge_reg].
      rewrite (wrap_small S8 bit), (wrap_small S32 bit), (wrap_small S64 bit) by (cbn; lia). reflexivity. }
    rewrite Finish.
    assert (Eval : inst_step ge (frame_of lo (mkLFrame f st locals None (Exec b (i::locs ++ rest) j))) m i =
      Some (IContinue (put d (WInt bit) (view pm st)) locals m)).
    { pose proof (Input n (or_introl eq_refl) left Left) as X.
      assert (Bit : cond_bit cc (int_class half) (get_reg z (home_register left) u) (source_value z src u) = Some bit).
      { apply (compare_bit half cc suffix _ _ h u Code); [apply wrap_range|destruct src; apply wrap_range]. }
      unfold i,pm,z in *. destruct half; cbn -[value_x view cond_bit lo_place source_value get_reg] in X,Y,Bit |- *;
        rewrite X,Y; cbn -[cond_bit source_value get_reg]; rewrite Bit; reflexivity. }
    destruct (write_result md entry ge f pl rc st locals cs b locs rest j m fuel d W _ _ u v dest bit Skip Plan Context
      (or_introl eq_refl) Member Unique Home Saved Rep eq_refl eq_refl
      (fun s Body => low_byte _ _ _ _ _ _ (flags_body _ _ _ _ _ _ _ Body))
      (wrap_small S32 bit ltac:(cbn; lia)) Eval) as (next & Path & End).
    exists next. split; [exact Path|]. left. split; [reflexivity|exact End].
Qed.

(** ## Facts at a cut

    The family test sees the allocator's plan, not the live operands.
    The site proof must identify the pending instruction, supply the
    values of its live inputs and locate its successor in the file. *)
Section Sites.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines outputs)) (ge : genv).

Definition boundaries x l pc lines successor :=
  position outputs (index x) (fn x) (lowered x) (context x) (lf_at (lc_frame l)) pc lines /\
  (forall j, (pc < j < pc + List.length lines)%nat -> cuts outputs md j = false) /\
  (forall dst next j, lreachable ge (layout_of md) l next -> successor dst next ->
    destination (output_lines outputs) (pc + List.length lines)%nat dst j ->
    ordinary_cut outputs md j /\ (exists y, site outputs md y next j) /\ frame_ready next).

Definition let_sites_by (route : routing a) accept (use : op -> class -> list value -> name -> class -> Prop) := forall x c l pc u ord eb off idx d k o args,
  action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
  accept (context x) d k o args = true -> site outputs md x l pc -> cuts outputs md pc = true ->
  inv_by w md outputs a ge allow_locals route c l pc u ->
  let f := fn x in let rc := context x in let pm := lo_place (layout_of md) f in
  exists entry, exists st locals cs locs rest j m fuel,
    l = cursor f st locals cs (eb_label eb) (Let d k o args::locs ++ rest) j m fuel /\ prepared_insts locs = [] /\
    active_frame w md outputs a c entry l u /\
    Abi.lower_function (Abi.module_symbols md) f = Some (lowered x) /\
    allocated_context (Abi.module_symbols md) f (lowered x) = Some rc /\
    In (d,k) (pm_temps pm) /\ (forall t, In (d,t) (pm_temps pm) -> t = k) /\
    (has_location rc d = true ->  integer_destination pm rc c entry m u d) /\
    (forall n t, use o k args n t -> has_location rc n = true ->
      integer_input ge pm rc c entry m st u n t) /\
    boundaries x l pc (emitted x) (after_let f locals cs (eb_label eb) rest j m fuel).

(** When the compiler omits an instruction, the processor has no work
    to do for it. After writing the result we skip these instructions
    to find where the next group starts. *)
Lemma home_sites_by (route : routing a) accept use : validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  (forall x ord eb off idx d k o args,
    action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
    accept (context x) d k o args = true ->
    scalar_class k /\ (forall f, Validate.valid_inst md (Validate.temp_defs f) (Let d k o args) = true ->
      forall n j, use o k args n j -> In (Tmp n) args /\ exists t, In (n,t) (function_temps f) /\ readable_as t j) /\
      resumes outputs md x = []) -> let_sites_by route accept use.
Proof.
  intros V Plain Keep Built Typed Form x c l pc u ord eb off idx d k o args Act Ok (X & Fn & List & Match) Cut
    [Ready Outside Origin Path Replay Map Phase _] f rc pm.
  destruct (Form _ _ _ _ _ _ _ _ _ Act Ok) as (Kind & Args & Empty).
  unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start outputs x /\ instruction_at x ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  destruct Phase as [inner fr st cs fuel pc u Frame _ _ _ _|l pc u Control [entry State] _|l pc u r z Resume _ _|].
  4: { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. subst f rc pm. destruct l as [[f st locals doom pt] cs m fuel].
    destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
    pose proof (here _ _ _ _ _ _ _ _ State) as Rep.
    pose proof (bounds_at _ _ _ _ _ _ _ _ State) as Bounds.
    pose proof (instruction_position outputs _ _ _ _ _ _ Act Site) as Pos.
    destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & Shape).
    assert (Src : SelectLayout.source g = [Let d k o args]) by (destruct Kind as [[->| ->]|[->| ->]]; exact Shape).
    pose proof Aligned as (Name & _ & Body & Ops & _).
    destruct (item_facts _ _ X) as (At & _ & P & C & _). apply nth_error_In in At.
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site outputs md x X List ord b eb (pre ++ [g]) post B E Next)
      as (Cut' & locs & rest & Tail & Skip & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Src,Tail,Name in Point. cbn [app] in Point. subst pt.
    assert (End : (start outputs x + List.length (emitted x))%nat =
      (S (List.length (before_block outputs (index x) (fn x) (lowered x) (context x) ord)) +
       List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
    { unfold start,emitted. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
    assert (I : In (Let d k o args) (b_insts b)).
    { rewrite Body,flat_map_app. apply in_or_app. left. apply in_or_app. right. cbn [flat_map]. rewrite Src. now left. }
    assert (Chosen : In (EPlain idx (PInst (FPlain (Let d k o args)))) (eb_insts eb)).
    { rewrite Ops,flat_map_app. apply in_or_app. right. cbn [flat_map]. rewrite Pick. now left. }
    apply nth_error_In in B,E.
    assert (D : In (d,k) (function_temps (fn x))).
    { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right.
      apply in_flat_map. exists (Let d k o args). split; [exact I|now left]. }
    exists entry,st,locals,cs,locs,rest,(b_jump b),m,fuel. split; [reflexivity|]. split; [exact Skip|].
    split; [exact State|]. split; [exact P|]. split; [exact C|]. unfold layout_of. rewrite allocated_inventory.
    split; [exact D|]. split.
    + intros t T. exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V At) T D).
    + split.
      * assert (Kept : In d (materialized (fn x) (allocated_blocks (lowered x)))).
        { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact E|]. apply in_or_app. right.
          apply in_flat_map. eexists. split; [exact Chosen|now left]. }
        pose proof (scalar_home _ _ _ _ _ _ V At P C D Kind Kept) as Home.
        unfold has_location,integer_destination. destruct (nm_find d _) as [r|] eqn:Reg.
        { intros _. split; [exact Home|exact (saved_destination _ _ _ _ _ _ C Reg)]. }
        destruct (slot _ _) as [off'|] eqn:Place; [|discriminate]. intros _.
        specialize (Home off' eq_refl). exists off'. split; [reflexivity|]. split; [exact Home|].
        cbn [layout_of allocated_layout lo_place] in Home. unfold function_placement in Home. rewrite P,C in Home.
        apply slot_accessible; [exact Bounds|exact (slots _ _ _ _ _ _ _ _ State _ _ d k off' P C D (or_introl (eq_sym Home)))|].
        destruct Rep as (p & ctx & _ & _ & Body'). exact (proj1 (body_frame _ _ _ _ _ Body')).
      * split.
        -- intros n width Use. destruct (LocatedLive.facts _ _ V At) as (_ & _ & _ & _ & _ & _ & Blocks).
           apply forallb_forall with (x:=b) in Blocks; [|exact B]. unfold Validate.valid_block in Blocks.
           repeat rewrite andb_true_iff in Blocks. destruct Blocks as [[[_ Insts] _] _].
           apply forallb_forall with (x:=Let d k o args) in Insts; [|exact I].
           destruct (Args _ Insts n width Use) as (InArgs & t & Def & K).
           (intros Loc; eapply read_home); [exact V|exact Plain|exact Keep|exact At|exact P|exact C|exact E|exact Chosen|
             apply Amd64EmitFusion.value_names; exact InArgs|exact Def|exact K|exact Bounds|exact Rep|exact (Typed _ _ Ready Path)|exact Loc|].
           intros _ name ty off' InT Home. cbn [layout_of allocated_layout lo_place] in InT,Home. unfold function_placement in InT,Home. rewrite P,C in InT,Home. exact (slots _ _ _ _ _ _ _ _ State _ _ name ty off' P C InT (or_introl (eq_sym Home))).
        -- split; [exact Pos|]. split.
           ++ intros j Range. apply (window_interior outputs md x (start outputs x) j Built X (Nat.le_refl _)).
              unfold window. rewrite Empty,Nat.sub_diag. exact Range.
           ++ intros dst next j _ [-> [st' ->]] Dest. cbn [destination] in Dest. subst j. rewrite End.
              split; [exact Cut'|]. split; [apply Site'; [reflexivity|now rewrite Name]|].
              split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
  - subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound outputs md _ _ R).
    destruct (file_apart outputs md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

Definition uniform_use o k args n t := In (Tmp n) args /\ t = operand_class o k.

Lemma integer_sites_by (route : routing a) accept : validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  (forall x ord eb off idx d k o args,
    action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
    accept (context x) d k o args = true ->
    (k = W \/ k = L) /\ integer_args md d k o args /\ resumes outputs md x = []) -> let_sites_by route accept uniform_use.
Proof.
  intros V Plain Keep Built Typed Form. apply (home_sites_by route _ _ V Plain Keep Built Typed).
  intros x ord eb off idx d k o args Act Ok. destruct (Form _ _ _ _ _ _ _ _ _ Act Ok) as (Kind & Args & Empty).
  split; [now left|]. split; [|exact Empty]. intros f Valid n j [Use ->]. split; [exact Use|now apply (Args f Valid)].
Qed.

Lemma let_stays (route : routing a) accept :
  (forall rc d k o args, accept rc d k o args = true -> straight_assignment k o = true) ->
  forall x, let_family accept x = true -> stays_on route (emitted x).
Proof.
  intros Form x. unfold let_family,emitted.
  destruct (action x) as [| |ord eb off ei| |]; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i; try discriminate.
  intro Ok. apply assignment_stays. exact (Form _ _ _ _ _ Ok).
Qed.

Lemma run_let_by {result : FileCall.exit_contract} (route : routing a) accept :
  (forall x, let_family accept x = true -> stays_on route (emitted x)) ->
  let_sites_by route accept uniform_use ->
  (forall c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u,
    let sy := Abi.module_symbols md in let lo := layout_of md in let pm := lo_place lo f in
    prepared_insts locs = [] -> accept rc d k o args = true -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
    In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
    (forall r, nm_find d (rc_reg rc) = Some r -> pm_home pm d = HReg r /\
       (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc))) ->
    (forall t, In (Tmp t) args -> forall r, nm_find t (rc_reg rc) = Some r ->
      value_x ge (view pm st) (operand_class o k) (Tmp t) = Some (WInt (get_reg (integer_size (operand_class o k)) (home_register r) u))) ->
    let i := Let d k o args in let lines := reinst_lines rc b (EPlain idx (PInst (FPlain i))) in
    lines <> [] /\ private_impl result md c entry a ge lo lines
      (cursor f st locals cs b (i::locs ++ rest) j m fuel) u (after_let f locals cs b rest j m fuel)) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) (let_family accept).
Proof.
  intros Stay Sites Local Origins x c l pc u Ok Site Cut _ Inv. specialize (Stay x Ok). unfold let_family in Ok.
  destruct (action x) as [| |ord eb off ei| |] eqn:Act; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  destruct (Sites x c l pc u _ _ _ _ _ _ _ _ Act Ok Site Cut Inv) as
    (entry & st & locals & cs & locs & rest & j & m & fuel & -> & Skip & Rep & Plan & Context & Member & Unique & Home & Input & Pos & Interior & Exit).
  unfold emitted in Stay,Pos,Interior,Exit. rewrite Act in Stay,Pos,Interior,Exit.
  destruct (Local c entry _ _ idx _ st locals cs (eb_label eb) locs rest j m fuel _ _ _ _ u Skip Ok Plan Context Member Unique
    ltac:(intros r Reg; unfold has_location,integer_destination in Home; rewrite Reg in Home; apply Home; reflexivity)
    ltac:(intros n Use r Reg; specialize (Input n _ (conj Use eq_refl)); unfold has_location,integer_input in Input;
      rewrite Reg in Input; apply Input; reflexivity))
    as (Nonempty & Impl).
  exact (run_position_by w md outputs a ge allow_locals route x c entry _ pc u _ _ Stay Origins Site Inv Pos Nonempty Rep ltac:(discriminate) Impl Interior Exit).
Qed.

Definition run_let {result : FileCall.exit_contract} hs accept :=
  run_let_by (result:=result) (FileRun a hs) accept (fun _ _ => file_stays a hs _).

(** Several instructions can use the same proof that the stack frame
    has enough space. For each instruction we check where the compiler
    put its operands and how many bytes each one occupies. *)
Lemma run_let_homes_by {result : FileCall.exit_contract} (route : routing a) accept :
  (forall x, let_family accept x = true -> stays_on route (emitted x)) ->
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  (forall x ord eb off idx d k o args,
    action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
    accept (context x) d k o args = true -> scalar_class k /\ resumes outputs md x = []) ->
  (forall c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u,
    let sy := Abi.module_symbols md in let lo := layout_of md in let pm := lo_place lo f in
    prepared_insts locs = [] -> accept rc d k o args = true -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
    In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
    (has_location rc d = true -> integer_destination pm rc c entry m u d) ->
    (forall classes n t, op_arg_classes o k = Some classes -> In (Tmp n,t) (combine args classes) ->
      scalar_class t -> has_location rc n = true -> integer_input ge pm rc c entry m st u n t) ->
    let i := Let d k o args in let lines := reinst_lines rc b (EPlain idx (PInst (FPlain i))) in
    lines <> [] /\ private_impl result md c entry a ge lo lines
      (cursor f st locals cs b (i::locs ++ rest) j m fuel) u (after_let f locals cs b rest j m fuel)) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) (let_family accept).
Proof.
  intros Stay V Plain Keep Built Typed Form Local.
  assert (Sites : let_sites_by route accept typed_use).
  { apply (home_sites_by route _ _ V Plain Keep Built Typed). intros x ord eb off idx d k o args Act Ok.
    destruct (Form _ _ _ _ _ _ _ _ _ Act Ok) as [Kind Empty]. split; [exact Kind|]. split; [|exact Empty].
    intros f Valid n t. exact (typed_arg _ _ _ _ _ _ _ _ Kind Valid). }
  intros Origins x c l pc u Ok Site Cut _ Inv. specialize (Stay x Ok). unfold let_family in Ok.
  destruct (action x) as [| |ord eb off ei| |] eqn:Act; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  destruct (Sites x c l pc u _ _ _ _ _ _ _ _ Act Ok Site Cut Inv) as
    (entry & st & locals & cs & locs & rest & j & m & fuel & -> & Skip & Rep & Plan & Context & Member & Unique & Home & Input & Pos & Interior & Exit).
  unfold emitted in Stay,Pos,Interior,Exit. rewrite Act in Stay,Pos,Interior,Exit.
  destruct (Local c entry _ _ idx _ st locals cs (eb_label eb) locs rest j m fuel _ _ _ _ u Skip Ok Plan Context Member Unique
    (fun Loc => Home Loc)
    (fun classes n t Classes Pair Kind Loc => Input n t (ex_intro _ classes (conj Classes (conj Pair Kind))) Loc))
    as (Nonempty & Impl).
  exact (run_position_by w md outputs a ge allow_locals route x c entry _ pc u _ _ Stay Origins Site Inv Pos Nonempty Rep ltac:(discriminate) Impl Interior Exit).
Qed.

Definition run_let_homes {result : FileCall.exit_contract} hs accept :=
  run_let_homes_by (result:=result) (FileRun a hs) accept (fun _ _ => file_stays a hs _).

Lemma compare_form x ord eb off idx d k o args :
  action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
  compare_ok (context x) d k o args = true ->
  (k = W \/ k = L) /\ integer_args md d k o args /\ resumes outputs md x = [].
Proof.
  intros Act Ok. unfold compare_ok in Ok. destruct k; try discriminate. destruct o; try discriminate.
  destruct args as [|[n| |] [|y [|]]]; try discriminate.
  match type of Act with context [Cmp ?cc ?ck] => rename cc into comparison; rename ck into kind end.
  destruct (cond_code comparison) as [suffix|] eqn:Code;
    destruct (nm_find n (rc_reg (context x))) as [left|] eqn:Left;
    destruct (nm_find d (rc_reg (context x))) as [dest|] eqn:Dest;
    destruct kind; try discriminate; split; [auto|split|auto|split].
  1,3: intros f Valid t Use; cbn [Validate.valid_inst op_arg_classes combine forallb fst snd] in Valid;
    repeat rewrite andb_true_iff in Valid; destruct Valid as [_ [_ [A [B _]]]];
    destruct Use as [Eq|[Eq|[]]]; [injection Eq as <-|subst y]; eapply integer_use; [|exact A| |exact B]; auto.
  all: unfold resumes,emitted; rewrite Act; unfold reinst_lines,rpinst_lines,rlet_lines;
    rewrite Dest; cbn [x87_op float_compute sse_class rint_op_into class_half]; rewrite Code;
    cbn [rcompare_flags]; rewrite Left; unfold rcompare_with_reg;
    destruct y; try discriminate; cbn [rhs direct_src_operand] in Ok |- *;
    match type of Ok with context [option_map _ ?v] => destruct v end; discriminate || reflexivity.
Qed.

Theorem run_compare_by {result : FileCall.exit_contract} (route : routing a) : validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_compare.
Proof.
  intros V Plain Keep Built Typed. apply run_let_by; [|exact (integer_sites_by route _ V Plain Keep Built Typed compare_form)|].
  { apply let_stays. intros rc d k o args Ok. destruct k,o; try discriminate.
    destruct args as [|[n| |] [|y [|]]]; try discriminate.
    match goal with |- context [Cmp _ ?kind] => destruct kind end; discriminate || reflexivity. }
  intros c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
  unfold compare_ok in Ok. destruct k; try discriminate. destruct o; try discriminate.
  destruct args as [|[n| |] [|y [|]]]; try discriminate.
  match goal with |- context [Cmp ?cc ?ck] => rename cc into comparison; rename ck into kind end.
  destruct (cond_code comparison) as [suffix|] eqn:Code;
    destruct (nm_find n (rc_reg rc)) as [left|] eqn:Left;
    destruct (nm_find d (rc_reg rc)) as [dest|] eqn:Dest;
    destruct kind; try discriminate;
    match type of Ok with context [rhs _ ?half _] =>
      destruct (rhs rc half y) as [[op src]|] eqn:Right; [|discriminate];
      destruct (Home dest eq_refl) as [Place Saved];
      exact (compare_register md c entry a ge pl rc idx f st locals cs b locs rest j m fuel d half comparison suffix n y u
        left dest op src Plan Context Skip Code Left Right Dest Member Unique Place Saved Input) end.
Qed.
Definition run_compare {result : FileCall.exit_contract} hs := run_compare_by (result:=result) (FileRun a hs).
End Sites.
End CallerMode.
