(** A two-address instruction can overwrite a source before the IR
    assigns its result. We follow the intervening register moves and
    check all the other homes at the end. No move touches a spilled
    [[capability]] or the caller's saved registers. *)

From Stdlib Require Import List String ZArith Relations Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditCompiler
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectFlight SelectDriver SelectInv SelectCompare
  Fuse Amd64Compiled LocatedAllocation LocatedTyped SelectLet Amd64EmitEffective Amd64EmitStack.
From Backend Require RegsProof Amd64EmitOperand.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition observed r := r = RBP \/ r = RSP \/ exists x, r = home_register x.

Definition unchanged u v dst := bytes v = bytes u /\ mapped v = mapped u /\
  forall r, observed r -> r <> dst -> get_reg S64 r v = get_reg S64 r u.

Definition delivered u dst x v := unchanged u v dst /\ get_reg S64 dst v = x.

Lemma replace_machine md s l u v dst x : delivered u dst x v -> wrap S64 x = x ->
  active md s l (set_reg S64 dst x u) -> active md s l v.
Proof.
  intros [[Bytes [_ Other]] Value] Small.
  assert (Same : forall r, observed r -> get_reg S64 r v = get_reg S64 r (set_reg S64 dst x u)).
  { intros r Obs. destruct (gpr_eqb r dst) eqn:E.
    - apply gpr_eqb_eq in E. subst r. now rewrite get_set_reg_same, Small by easy.
    - assert (r <> dst) by (intros ->; now rewrite gpr_eqb_refl in E).
      rewrite get_set_reg_other by assumption. now apply Other. }
  assert (Update : forall t, active md t l (set_reg S64 dst x u) -> active md t l v).
  { intros t (pl & rc & P & C & Homes & BP & SP & Thread & Saved & Words).
    exists pl,rc. split; [exact P|]. split; [exact C|]. constructor.
    - intros n k h Member At. specialize (Homes n k h Member At). destruct h; try exact Homes.
      + rewrite Same by (unfold observed; eauto). exact Homes.
      + unfold contents. rewrite Bytes. exact Homes.
    - unfold frame,stack. rewrite (Same RBP), (Same RSP) by (unfold observed; auto).
      split; [exact BP|]. split; [exact SP|]. split; [exact Thread|]. split.
      + intros r CS Miss. rewrite Same by (unfold observed; eauto). now apply Saved.
      + rewrite Bytes. exact Words. }
  apply Update.
Qed.

Section Sequence.
Context {rt code} (a : addresses rt code).

(** Each move advances the program counter. Only the last instruction
    advances the located machine, after both operands have been read. *)
Fixpoint sequence (lines : list line) u (post : machine -> Prop) : Prop :=
  match lines with
  | [] => post u
  | (Ins _ _ _ as line)::tail => uninterrupted (outside_code code) line = true /\ exists effect,
      register_line a line effect /\ forall h, sequence tail (effect h u) post
  | _ => False end.

Lemma sequence_fragment {result : FileCall.exit_contract} c ge lo l pc lines u post end_at :
  lines <> [] -> sequence lines u post ->
  (forall v, post v -> exists next, lreachable ge lo l next /\ end_at None next v) ->
  fragment result a c ge lo end_at lines pc l u.
Proof.
  revert pc u. induction lines as [|[| |op suf args|] tail IH]; try contradiction.
  intros pc u _ (_ & effect & Line & More) End. split; [apply Line|].
  intro h. rewrite (proj1 (proj2 Line h pc u)). specialize (More h).
  destruct tail as [|head tail].
  - destruct (End _ More) as (next & Path & Done). exists next. split; [exact Path|]. now left.
  - exists l. split; [apply rt_refl|]. left. split; [reflexivity|]. now apply IH.
Qed.

Lemma sequence_no_calls lines u post : sequence lines u post ->
  Forall (fun l => uninterrupted (outside_code code) l = true) lines.
Proof.
  revert u. induction lines as [|[| |op suf args|] tail IH]; try contradiction; [constructor|].
  intros u (No & effect & Line & More). constructor; [exact No|].
  eapply IH. apply (More (fun _ => false)).
Qed.

Lemma same_storage ge lo s l u next t v : private_step ge lo s l u next t ->
  bytes v = bytes t -> mapped v = mapped t -> private_step ge lo s l u next v.
Proof.
  intros [(Mem & CS & Roots & Map & Fn & Private) (ds & Steps & (Locals & Pending & Words) & Flow)] B M. split.
  - split; [exact Mem|]. split; [exact CS|]. split; [exact Roots|]. split; [congruence|].
    split; [exact Fn|intros p Outside; rewrite B; now apply Private].
  - exists ds. split; [exact Steps|]. split.
    + split; [exact Locals|]. split; [exact Pending|]. unfold untouched_words,contents in *. now rewrite B.
    + unfold slot_flow, writes_lower, contents in *. now rewrite B.
Qed.

Lemma finish_sequence {result : FileCall.exit_contract} md c entry ge pl rc f st locals cs b locs rest j m fuel d k o args u dst x lines :
  let sy := Abi.module_symbols md in let lo := layout_of md in let pm := lo_place lo f in
  let i := Let d k o args in let l := cursor f st locals cs b (i::locs ++ rest) j m fuel in
  prepared_insts locs = [] -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  (k = W \/ k = L) -> In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  pm_home pm d = HReg dst -> (In dst callee_saved_hregs -> exists off, In (dst,off) (rc_saves rc)) ->
  wrap (integer_size k) x = x -> inst_step ge (frame_of lo (lc_frame l)) m i =
    Some (IContinue (put d (WInt x) (view pm st)) locals m) ->
  lines <> [] -> sequence lines u (delivered u (home_register dst) x) ->
  private_impl result md c entry a ge lo lines l u (after_let f locals cs b rest j m fuel).
Proof.
  intros sy lo pm i l Skip P C K M U H S Range Eval Nonempty Seq _ Rep post.
  destruct lines as [|head tail]; [contradiction|]. intros pc _.
  eapply sequence_fragment; [exact Nonempty|exact Seq|]. intros v Done.
  destruct (write_result md entry ge f pl rc st locals cs b locs rest j m fuel d k o args u u dst x
    Skip P C K M U H S Rep eq_refl eq_refl (fun _ B => B) Range Eval)
    as (next & Path & [End State] & Effect).
  exists next. split; [exact Path|]. split.
  - split; [exact End|]. eapply replace_machine; [exact Done| |exact State].
    rewrite <- (proj2 Done). apply wrap_wrap.
  - destruct Done as [[Bytes [Map _]] _]. eapply same_storage; [exact Effect|exact Bytes|exact Map].
Qed.

Lemma move_first rc half n x dst tail u post : nm_find n (rc_reg rc) = Some x ->
  (forall v, unchanged u v (home_register dst) ->
    get_reg (width half) (home_register dst) v = get_reg (width half) (home_register x) u ->
    (forall r, r <> home_register dst -> get_reg (width half) r v = get_reg (width half) r u) ->
    sequence tail v post) ->
  sequence (rload_into rc (Tmp n) half (hreg64 dst) (hreg32 dst) ++ tail) u post.
Proof.
  intros X Next. unfold rload_into. rewrite X.
  destruct (String.eqb (hreg64 x) (hreg64 dst) && _) eqn:E.
  - apply andb_true_iff in E as [E _]. assert (x = dst) by (destruct x,dst; discriminate || reflexivity).
    subst x. apply Next; unfold unchanged; auto.
  - split; [reflexivity|]. set (z := width half). set (r := home_register dst).
    exists (fun _ v => set_reg z r (get_reg z (home_register x) v) v). split.
    + apply ordinary_register with (i:=IMov z (SReg (home_register x)) r); try reflexivity.
      unfold z,r. destruct half,x,dst; reflexivity.
    + intro h. apply Next.
      * split; [reflexivity|]. split; [reflexivity|]. intros. now apply get_set_reg_other.
      * unfold r,z. rewrite get_set_reg_same by easy. apply wrap_wrap.
      * intros. now apply get_set_reg_other.
Qed.
End Sequence.

Lemma delivered_flags half dst v u h eff x : unchanged u v dst ->
  delivered u dst (wrap (width half) x) (set_flags h eff (set_reg (width half) dst x v)).
Proof.
  intros (B & M & O). split.
  - split; [exact B|]. split; [exact M|]. intros r Obs Ne.
    rewrite get_reg_set_flags, get_set_reg_other by assumption. now apply O.
  - rewrite get_reg_set_flags. unfold get_reg. destruct half; cbn [width];
      rewrite ?regs_set_reg_32, ?regs_set_reg_64, ?wrap_wrap, ?(wrap_wider S32 S64) by (cbn; lia); reflexivity.
Qed.

Lemma product_bits z x y : wrap z (signed_at z x * signed_at z y) = wrap z (x * y).
Proof.
  pose proof (size_modulus_pos z).
  unfold wrap. rewrite Z.mul_mod by lia. fold (wrap z (signed_at z x)) (wrap z (signed_at z y)).
  rewrite !wrap_signed_at. symmetry. apply Z.mul_mod. lia.
Qed.

Inductive calculation := Minus | Mask | Union | Toggle | Product | Opposite.
Definition operation t := match t with
  | Minus => Sub | Mask => And | Union => Or | Toggle => Xor | Product => Mul | Opposite => Neg end.
Definition operands t n y := match t with Opposite => [Tmp n] | _ => [Tmp n;y] end.
Definition answer t z x y := match t with
  | Minus => wrap z (x-y) | Mask => Z.land x y | Union => Z.lor x y | Toggle => Z.lxor x y
  | Product => wrap z (x*y) | Opposite => wrap z (-x) end.

Lemma answer_range t z x y : wrap z x = x -> wrap z y = y ->
  wrap z (answer t z x y) = answer t z x y.
Proof.
  intros X Y. destruct t; cbn [answer]; try apply wrap_wrap;
    rewrite <- X at 2; rewrite <- Y at 2; unfold wrap,size_modulus;
    apply Z.bits_inj'; intros i Hi;
    rewrite Z.testbit_mod_pow2, ?Z.land_spec, ?Z.lor_spec, ?Z.lxor_spec, !Z.testbit_mod_pow2 by
      (destruct z; cbn; lia); destruct (i <? size_bits z); reflexivity.
Qed.

Definition mnemonic t := match t with
  | Minus => "sub" | Mask => "and" | Union => "or" | Toggle => "xor" | Product => "imul" | Opposite => "neg" end.
Definition instruction_for t z src dst := match t with
  | Opposite => IUnary UNeg z dst
  | Product => match src with SReg r => IMulReg z r dst | SImm n => IMulImm z n dst dst end
  | _ => IBinary (match t with Minus => BSub | Mask => BAnd | Union => BOr | _ => BXor end) z src dst end.
Definition final_args t arg dst := match t with Opposite => [reg dst] | _ => [arg;reg dst] end.

Lemma final_step t half src dst u h :
  let z := width half in let x := get_reg z dst u in let y := source_value z src u in
  exists eff, Amd64Step.step h (instruction_for t z src dst) u =
    Amd64Step.Next (set_flags h eff (set_reg z dst (answer t z x y) u)).
Proof.
  intros z x y. destruct t; try (eexists; reflexivity).
  destruct src as [n|r].
  - exists (imul_flags z (signed_at z x * signed_at z n)).
    unfold y,x. cbn [answer source_value]. unfold z. destruct half;
      cbn [width instruction_for Amd64Step.step]; unfold set_reg; cbn [merge_reg];
      rewrite wrap_wrap, product_bits; unfold wrap; rewrite Z.mul_mod_idemp_r by (cbn; lia); reflexivity.
  - exists (imul_flags z (signed_at z (get_reg z r u) * signed_at z x)).
    unfold y,x. cbn [answer source_value]. unfold z. destruct half;
      cbn [width instruction_for Amd64Step.step]; unfold set_reg; cbn [merge_reg];
      rewrite wrap_wrap, product_bits, (Z.mul_comm (get_reg _ r u)); reflexivity.
Qed.

Lemma direct_line {rt code} (a : addresses rt code) t half src dst arg :
  let z := width half in let r := home_register dst in
  let line := ins (mnemonic t) (class_suffix half) (final_args t arg (hreg_at dst half)) in
  audit_decode line = Some (Ordinary (instruction_for t z src r)) ->
  forall u (post : machine -> Prop), (forall h eff, post (set_flags h eff (set_reg z r
    (answer t z (get_reg z r u) (source_value z src u)) u))) -> sequence a [line] u post.
Proof.
  intros z r line Decode u post End. unfold line,ins. split; [destruct t; reflexivity|].
  set (i := instruction_for t z src r).
  set (effect := fun h v => match Amd64Step.step h i v with Amd64Step.Next w => w | _ => v end).
  exists effect. split.
  - apply ordinary_register with (i:=i); try exact Decode; try (destruct t; reflexivity).
    + destruct t,half,arg; reflexivity.
    + unfold i. destruct t,src; reflexivity.
    + intros h v. unfold effect,i,z. destruct (final_step t half src r v h) as [eff E]. now rewrite E.
    + intros h v. unfold effect,i,z. destruct (final_step t half src r v h) as [eff E]. now rewrite E.
  - intro h. unfold effect,i,z. destruct (final_step t half src r u h) as [eff E]. rewrite E. apply End.
Qed.

Definition select_calc o args := match o,args with
  | Sub,[Tmp n;y] => Some (Minus,n,y) | And,[Tmp n;y] => Some (Mask,n,y)
  | Or,[Tmp n;y] => Some (Union,n,y) | Xor,[Tmp n;y] => Some (Toggle,n,y)
  | Mul,[Tmp n;y] => Some (Product,n,y) | Neg,[Tmp n] => Some (Opposite,n,Const 0)
  | _,_ => None end.

Definition direct_case t x dst src := match src with
  | SReg _ => match t with Opposite => false | _ => true end
  | SImm iv => match t with Minus => hreg_eqb x dst && negb (iv =? 0) | _ => true end end.

Definition alu_ok rc d k o args := match k,select_calc o args with
  | (W|L),Some (t,n,y) =>
    match nm_find n (rc_reg rc), nm_find d (rc_reg rc), rhs rc (match k with W => true | _ => false end) y with
    | Some x,Some dst,Some (_,src) => direct_case t x dst src
    | _,_,_ => false end
  | _,_ => false end.
Definition fam_alu := let_family alu_ok.

Lemma alu_shape rc d k o args : alu_ok rc d k o args = true ->
  exists half t n y x dst arg src, k = int_class half /\ o = operation t /\ args = operands t n y /\
    (t = Opposite -> y = Const 0) /\ nm_find n (rc_reg rc) = Some x /\ nm_find d (rc_reg rc) = Some dst /\
    rhs rc half y = Some (arg,src) /\ direct_case t x dst src = true.
Proof.
  unfold alu_ok. destruct (select_calc o args) as [[[t n] y]|] eqn:Sel; [|destruct k; discriminate].
  assert (Info : o = operation t /\ args = operands t n y /\ (t = Opposite -> y = Const 0)).
  { unfold select_calc in Sel. destruct o; try discriminate; destruct args as [|[m| |] [|v [|]]];
      try discriminate; injection Sel as <- <- <-; repeat split; congruence. }
  destruct Info as [-> [-> Unary]]. destruct k; try discriminate;
    destruct (nm_find n _) as [x|] eqn:X; try discriminate; destruct (nm_find d _) as [dst|] eqn:D; try discriminate.
  - destruct (rhs rc true y) as [[arg src]|] eqn:Y; try discriminate.
    intro H. exists true,t,n,y,x,dst,arg,src. repeat split; assumption.
  - destruct (rhs rc false y) as [[arg src]|] eqn:Y; try discriminate.
    intro H. exists false,t,n,y,x,dst,arg,src. repeat split; assumption.
Qed.

Definition calc_lines rc half t n y dst := rint_op_into rc (operation t) (int_class half) (operands t n y)
  (Some dst) (hreg64 dst) (hreg32 dst).

Lemma calc_emitted rc b idx d half t n y dst : nm_find d (rc_reg rc) = Some dst ->
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (int_class half) (operation t) (operands t n y))))) =
    calc_lines rc half t n y dst.
Proof. intro D. destruct t,half; unfold reinst_lines,rpinst_lines,rlet_lines; rewrite D; reflexivity. Qed.

(** When the destination holds the second operand, subtraction saves
    that operand in RCX. A commutative operation swaps its operands
    unless both already occupy the destination. *)
Lemma alias_sequence {rt code} (a : addresses rt code) rc half t n m x dst u :
  nm_find n (rc_reg rc) = Some x -> nm_find m (rc_reg rc) = Some dst -> t <> Opposite ->
  let z := width half in let r := home_register dst in
  let v := answer t z (get_reg z (home_register x) u) (get_reg z r u) in
  let lines := calc_lines rc half t n (Tmp m) dst in
  lines <> [] /\ sequence a lines u (delivered u r v).
Proof.
  intros X Y Binary z r v lines.
  assert (Save : (t = Minus \/ dst = x) -> lines <> [] /\ sequence a lines u (delivered u r v)).
  { intro Case. assert (E : lines = ins "mov" (class_suffix half) [reg (hreg_at dst half);reg (reg_name "c" half)] ::
      rload_into rc (Tmp n) half (hreg64 dst) (hreg32 dst) ++
      [ins (mnemonic t) (class_suffix half) (final_args t (reg (reg_name "c" half)) (hreg_at dst half))]).
    { unfold lines,calc_lines. destruct Case as [->| <-]; destruct half; try destruct t; try contradiction;
        cbv beta iota zeta delta [rint_op_into operation operands int_class class_half rmul_into rsub_into ralu_comm_into val_uses_hreg rload];
        rewrite ?X,?Y,?RegsProof.hreg_eqb_refl; cbn [andb negb]; rewrite ?Y,?RegsProof.hreg_eqb_refl; reflexivity. }
    rewrite E. split; [discriminate|]. split; [reflexivity|].
    exists (fun _ s => set_reg z RCX (get_reg z r s) s). split.
    - apply ordinary_register with (i:=IMov z (SReg r) RCX); try reflexivity; destruct half,dst; reflexivity.
    - intro h. apply (move_first a _ _ _ _ _ _ _ _ X). intros mid (B & M & O) Left Other.
      apply (direct_line a t half (SReg RCX) dst (reg (reg_name "c" half))).
      + destruct t,half,dst; reflexivity.
      + intros h' eff. assert (Keep : unchanged u mid r).
        { split; [exact B|]. split; [exact M|]. intros s Obs Ne. rewrite O by assumption.
          apply get_set_reg_other. destruct Obs as [->|[->|[g ->]]]; try discriminate. destruct g; discriminate. }
        cbn [source_value]. rewrite Left,Other by (destruct dst; discriminate).
        rewrite get_set_reg_other by (destruct x; discriminate). fold z.
        rewrite get_set_reg_same by easy. rewrite (wrap_small _ _ (get_reg_range _ _ _)).
        pose proof (delivered_flags half r mid u h' eff v Keep) as Done.
        unfold v,z in Done. rewrite answer_range in Done by apply wrap_wrap. exact Done. }
  destruct (hreg_eqb dst x) eqn:Ne; [apply Save; right; now apply RegsProof.hreg_eqb_spec|].
  assert (Swap : t <> Minus \/ t = Minus) by (destruct t; auto; left; discriminate).
  destruct Swap as [Comm|Sub]; [|apply Save; now left].
  assert (E : lines = rload_into rc (Tmp m) half (hreg64 dst) (hreg32 dst) ++
    [ins (mnemonic t) (class_suffix half) (final_args t (reg (hreg_at x half)) (hreg_at dst half))]).
  { unfold lines,calc_lines. destruct t,half; try contradiction;
      cbv beta iota zeta delta [rint_op_into operation operands int_class class_half rmul_into ralu_comm_into val_uses_hreg direct_src_operand];
      rewrite Y,X,RegsProof.hreg_eqb_refl,Ne; cbn [andb negb]; rewrite X,Ne; reflexivity. }
  rewrite E. split; [intro Eq; apply app_eq_nil in Eq; discriminate (proj2 Eq)|].
  apply (move_first a _ _ _ _ _ _ _ _ Y). intros mid Keep Left Other.
  apply (direct_line a t half (SReg (home_register x)) dst (reg (hreg_at x half))).
  - pose proof (allocated_spelling x half) as A. pose proof (allocated_spelling dst half) as B.
    destruct t,half; unfold hreg_at,alu_size in A,B;
      lazy -[register hreg32 hreg64 home_register]; rewrite ?A,B; reflexivity.
  - intros h eff. cbn [source_value]. rewrite Left,Other by (destruct x,dst; discriminate).
    pose proof (delivered_flags half r mid u h eff v Keep) as Done.
    unfold v,z in Done. rewrite answer_range in Done by apply wrap_wrap.
    unfold r in *. destruct t; try contradiction; cbn [answer];
      first [rewrite Z.land_comm | rewrite Z.lor_comm | rewrite Z.lxor_comm | rewrite Z.mul_comm]; exact Done.
Qed.

Lemma calc_sequence {rt code} (a : addresses rt code) rc half t n y x dst arg src u :
  nm_find n (rc_reg rc) = Some x -> rhs rc half y = Some (arg,src) -> direct_case t x dst src = true ->
  let z := width half in let r := home_register dst in let v := answer t z (get_reg z (home_register x) u) (source_value z src u) in
  let lines := calc_lines rc half t n y dst in
  lines <> [] /\ sequence a lines u (delivered u r v).
Proof.
  intros X Y Case z r v lines.
  assert (Direct : src <> SReg r -> lines = rload_into rc (Tmp n) half (hreg64 dst) (hreg32 dst) ++
      [ins (mnemonic t) (class_suffix half) (final_args t arg (hreg_at dst half))] ->
    audit_decode (ins (mnemonic t) (class_suffix half) (final_args t arg (hreg_at dst half))) =
      Some (Ordinary (instruction_for t z src r)) ->
    lines <> [] /\ sequence a lines u (delivered u r v)).
  { intros Different E Decode. rewrite E. split; [intro Eq; apply app_eq_nil in Eq; discriminate (proj2 Eq)|].
    apply (move_first a _ _ _ _ _ _ _ _ X). intros mid Keep Left Other.
    apply (direct_line a t half src dst arg Decode). intros h eff.
    assert (Right : source_value z src mid = source_value z src u).
    { destruct src as [iv|q]; [reflexivity|]. apply Other. intro Eq. subst q. now apply Different. }
    fold z r. fold z r in Left. rewrite Left,Right.
    pose proof (delivered_flags half r mid u h eff v Keep) as Done.
    unfold v,z in Done. rewrite answer_range in Done by (destruct src; apply wrap_wrap).
    exact Done. }
  unfold rhs in Y. destruct y as [m|i|]; try discriminate.
  - destruct (nm_find m _) as [q|] eqn:Q; try discriminate. injection Y as <- <-.
    destruct (hreg_eqb dst q) eqn:Ne.
    { apply RegsProof.hreg_eqb_spec in Ne. subst q. apply (alias_sequence a _ _ _ _ _ _ _ _ X Q).
      intro Eq. subst t. discriminate. }
    apply Direct; [unfold r; destruct dst,q; discriminate| |].
    + unfold lines,calc_lines. destruct t,half;
        cbv beta iota zeta delta [rint_op_into operation operands int_class class_half rmul_into rsub_into ralu_comm_into val_uses_hreg direct_src_operand];
        rewrite ?Q,?Ne; cbn [andb]; rewrite ?Q,?Ne; reflexivity.
    + pose proof (allocated_spelling q half) as A. pose proof (allocated_spelling dst half) as B.
      unfold z,r. destruct t,half; unfold hreg_at,alu_size in A,B;
        lazy -[register hreg32 hreg64 home_register]; rewrite ?A,B; reflexivity.
  - destruct (integer_immediate half i) as [iv|] eqn:I; try discriminate. injection Y as <- <-.
    pose proof (selected_displacement _ _ _ I) as Fit.
    destruct t.
    { apply andb_true_iff in Case as [Same Nz]. apply RegsProof.hreg_eqb_spec in Same. subst x.
      apply negb_true_iff in Nz.
      assert (E : lines = [ins "sub" (class_suffix half) [imm iv;reg (hreg_at dst half)]]).
      { unfold lines,calc_lines. destruct half;
          cbv beta iota zeta delta [operation operands rint_op_into int_class class_half rsub_into];
          rewrite X,String.eqb_refl,I,Nz; reflexivity. }
      rewrite E. split; [discriminate|]. apply (direct_line a Minus half (SImm iv) dst (imm iv)).
      * pose proof (displacement_fits half _ Fit) as Fits.
        destruct half,dst; unfold alu_size in Fits; lazy -[immediate_fits]; now rewrite Fits.
      * intros h eff. pose proof (delivered_flags half r u u h eff v ltac:(unfold unchanged; auto)) as Done.
        unfold v,z in Done. cbn [answer] in Done. now rewrite wrap_wrap in Done. }
    4: { unfold lines,calc_lines,v,z,r. replace (rint_op_into _ _ _ _ _ _ _) with
        ([ins "imul" (class_suffix half) [imm iv;reg (hreg_at x half);reg (hreg_at dst half)]]).
        2: { destruct half; cbv beta iota zeta delta [operation operands int_class rint_op_into class_half rmul_into]; rewrite I,X; reflexivity. }
      split; [discriminate|]. split; [reflexivity|].
      set (p := signed_at z (get_reg z (home_register x) u) * signed_at z iv).
      exists (fun h w => let q := signed_at z (get_reg z (home_register x) w) * signed_at z iv in
        set_flags h (imul_flags z q) (set_reg z r q w)). split.
      - apply ordinary_register with (i:=IMulImm z iv (home_register x) r); try reflexivity;
          unfold r,z; pose proof (allocated_spelling x half) as A; pose proof (allocated_spelling dst half) as B;
          pose proof (displacement_fits half _ Fit) as Fits; destruct half; try reflexivity;
          unfold hreg_at,alu_size in A,B; unfold alu_size in Fits;
          lazy -[register hreg32 hreg64 home_register immediate_fits]; now rewrite A,B,Fits.
      - intro h. pose proof (delivered_flags half r u u h (imul_flags z p) p ltac:(unfold unchanged; auto)) as Done.
        unfold p,z in Done. rewrite product_bits in Done. cbn [answer source_value].
        unfold wrap. rewrite Z.mul_mod_idemp_r by (pose proof (size_modulus_pos (width half)); lia). exact Done. }
    all: apply Direct; [discriminate| |];
      [unfold lines,calc_lines; destruct half;
       cbv beta iota zeta delta [rint_op_into operation operands int_class class_half ralu_comm_into val_uses_hreg direct_src_operand];
       cbn [andb]; rewrite ?I; reflexivity|unfold z,r; pose proof (displacement_fits half _ Fit) as Fits;
       destruct half,dst; unfold alu_size in Fits; lazy -[immediate_fits]; now rewrite ?Fits].
Qed.

Lemma calc_args md d half t n y : integer_args md d (int_class half) (operation t) (operands t n y).
Proof.
  intros f Valid q Use. destruct t,half;
    cbn [operation operands int_class Validate.valid_inst op_arg_classes combine forallb fst snd] in Valid;
    repeat rewrite andb_true_iff in Valid; unfold operand_class; cbn [operation int_class op_arg_classes];
    destruct Use as [Eq|Tail].
  all: try (injection Eq as <-; eapply integer_use; [auto|tauto]).
  all: try contradiction.
  all: destruct Tail as [Eq|[]]; subst y; eapply integer_use; [auto|tauto].
Qed.

Lemma no_resumes outputs md item : Forall (fun l => uninterrupted (outside_code (output_lines outputs)) l = true) (emitted item) ->
  resumes outputs md item = [].
Proof.
  unfold resumes. generalize (start outputs item). intros pc No. revert pc.
  induction No as [|line tail H No IH]; intro pc; [reflexivity|]. cbn [numbered].
  rewrite (uninterrupted_line _ md _ H). apply IH.
Qed.

Theorem run_alu_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_alu.
Proof.
  intros V Plain Keep Built Typed. apply run_let_by.
  { apply let_stays. intros rc d k op args Ok.
    destruct (alu_shape _ _ _ _ _ Ok) as (half & t & n & y & x & dst & arg & src & -> & -> & -> & _).
    destruct half,t; reflexivity. }
  - apply (integer_sites_by w md outputs a ge route _ V Plain Keep Built Typed).
    intros item ord eb off idx d k o args Act Ok.
    destruct (alu_shape _ _ _ _ _ Ok) as (half & t & n & y & x & dst & arg & src & -> & -> & -> & _ & X & D & Y & Case).
    split; [destruct half; auto|]. split; [apply calc_args|]. apply no_resumes.
    unfold emitted. rewrite Act,(calc_emitted _ _ _ _ _ _ _ _ _ D).
    exact (sequence_no_calls a _ _ _ (proj2 (calc_sequence a _ _ _ _ _ _ _ _ _
      (mkMachine (fun _ => 0) (fun _ => false) (fun _ => 0) (fun _ => false)) X Y Case))).
  - intros c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (alu_shape _ _ _ _ _ Ok) as (half & t & n & y & x & dst & arg & src & -> & -> & -> & Unary & X & D & Y & Case).
    destruct (Home dst D) as [Place Saved].
    replace (operand_class (operation t) (int_class half)) with (int_class half) in Input by (destruct t,half; reflexivity).
    replace (integer_size (int_class half)) with (width half) in Input by (destruct half; reflexivity).
    pose proof (Input n ltac:(destruct t; now left) x X) as Left.
    destruct (direct_rhs rc half y arg src ge (view pm st) u Y) as (_ & Right & _).
    { intros q Eq. apply Input. destruct t; try (right; now left). specialize (Unary eq_refl). congruence. }
    destruct (calc_sequence a _ _ _ _ _ _ _ _ _ u X Y Case) as [Nonempty Seq].
    cbn zeta. rewrite (calc_emitted _ _ _ _ _ _ _ _ _ D). split; [exact Nonempty|].
    refine (finish_sequence a md c entry ge pl rc f st locals cs b locs rest j m fuel d (int_class half) _ _ u dst _ _
      Skip Plan Context ltac:(destruct half; auto) Member Unique Place Saved _ _ Nonempty Seq).
    + destruct half; apply answer_range; destruct src; apply wrap_wrap.
    + unfold pm,lo in *. destruct t,half;
        cbn -[value_x view lo_place get_reg source_value] in Left,Right |- *; rewrite Left,?Right; reflexivity.
Qed.

Theorem run_alu {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_alu.
Proof. exact (run_alu_by w md outputs a ge (FileRun a hs)). Qed.
End CallerMode.

Module AluExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "mix"(L %"x", L %"y") -> (RClass W) {
  @"entry": %"rhs" : L = Neg %"y";
            %"a" : L = Sub %"x", %"rhs";
            %"b" : L = Neg %"a";
            %"c" : L = Mul %"b", #17;
            %"d" : W = And %"c", #255;
            %"e" : W = Or %"d", #512;
            %"f" : W = Xor %"e", #4294967295;
            %"square" : W = Mul %"f", %"f" => ret %"square"
} }].
End AluExample.

Example selected_alu : Validate.valid AluExample.program = Some true /\
  match force_pieces (module_code_allocated AluExample.program) with Some _ => True | None => False end /\
  List.length (filter fam_alu (items AluExample.program)) = 8%nat.
Proof. vm_compute. repeat split. Qed.
