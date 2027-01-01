(** The compiler loads both alternatives before it tests the low word
    of the condition. The result can therefore reuse any input home.
    A spilled result takes one more instruction to reach its slot. *)
From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located LocatedAllocation LocatedTyped
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectDriver SelectInv SelectLet
  SelectCompare SelectALU SelectSpill SelectScratch SelectDivide Fuse Amd64Compiled
  Amd64AuditCompiler SelectRouting Amd64EmitStack.
From Backend Require LocatedSlots Amd64WordCompiler Amd64EmitFrame Amd64Lowering.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition pair := [ins "test" "l" [reg "edx";reg "edx"];
                    ins "cmovne" "q" [reg "rcx";reg "rax"]].
Definition core rc half t x y dst :=
  rload rc y (int_class half) "a" ++ rload rc x (int_class half) "c" ++
  rload rc t W "d" ++ pair ++ from_rax half dst.

Lemma lines rc b idx d half t x y :
  let dst := nm_find d (rc_reg rc) in
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (int_class half) Select [t;x;y])))) =
    core rc half t x y dst ++ write_back rc d dst.
Proof.
  cbn zeta. unfold reinst_lines,rpinst_lines,rlet_lines,core.
  destruct (nm_find d _) as [r|]; [rewrite app_nil_r|]; destruct half; try reflexivity; destruct r; reflexivity.
Qed.

Definition accepts rc d k o args := match k,o,args with
  | (W|L),Select,[t;x;y] => has_location rc d &&
    match locate rc t,locate rc x,locate rc y with Some _,Some _,Some _ => true | _,_,_ => false end
  | _,_,_ => false end.
Definition family := let_family accepts.

(** The allocator gives every non-proof definition a register or a
    slot. The validator excludes globals and gives the condition class W
    even when the alternatives have class L. *)
Theorem complete md f sy pl rc b d k args :
  validated md -> In (IFunc f) md -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> In b (fn_blocks f) ->
  In (Let d k Select args) (b_insts b) -> accepts rc d k Select args = true.
Proof.
  intros V M P C B I.
  destruct (Amd64WordCompiler.chosen_registers _ _ _ _ (LocatedSlots.slot_context _ _ _ _ C))
    as (tm & cm & ns & count & rm & Numbers & _ & Pass & Eq).
  assert (Home : forall n h, In (n,h) (Validate.temp_defs f) -> Validate.proof_class h = false -> has_location rc n = true).
  { intros n h D K. pose proof (proj2 (Amd64EmitFrame.assigned_home _ _ _ _ _ _ _ _ _ (rc_framed rc) n h V M P Numbers Pass D K)) as H.
    rewrite <- Eq in H. unfold Amd64EmitFrame.usable_home in H. unfold has_location.
    destruct (nm_find _ _); [reflexivity|]. destruct H as (off & -> & _). reflexivity. }
  assert (Arg : forall v h, Validate.valid_use (Validate.temp_defs f) h v = true -> (h = W \/ h = L) -> exists p, locate rc v = Some p).
  { intros [n|z|g] h U K; [|eexists; reflexivity|discriminate].
    unfold Validate.valid_use in U. destruct (lookup n _) as [a|] eqn:F; [|discriminate].
    destruct (lookup_some_in _ _ _ _ F) as (m & E & D). apply name_eqb_true in E. subst m.
    specialize (Home n a D ltac:(destruct K as [->| ->]; destruct a; discriminate || reflexivity)).
    unfold has_location in Home. unfold locate. destruct (nm_find _ _); [eexists; reflexivity|].
    destruct (slot _ _); [eexists; reflexivity|discriminate]. }
  assert (D : In (d,k) (Validate.temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. exists (Let d k Select args). split; [exact I|now left]. }
  pose proof (Amd64Lowering.validated_inst _ _ _ _ V M B I) as U.
  destruct k; try discriminate; destruct args as [|t [|x [|y [|]]]]; try discriminate;
    cbn [Validate.valid_inst op_arg_classes combine forallb fst snd] in U;
    repeat rewrite andb_true_iff in U; destruct U as [_ [_ [T [X [Y _]]]]];
    destruct (Arg _ _ T ltac:(auto)) as [r R]; destruct (Arg _ _ X ltac:(auto)) as [p A];
    destruct (Arg _ _ Y ltac:(auto)) as [q Q]; unfold accepts; rewrite (Home _ _ D eq_refl),R,A,Q; reflexivity.
Qed.

Lemma shape rc d k o args : accepts rc d k o args = true ->
  exists half t x y r p q, k = int_class half /\ o = Select /\ args = [t;x;y] /\
    has_location rc d = true /\ locate rc t = Some r /\ locate rc x = Some p /\ locate rc y = Some q.
Proof.
  unfold accepts. destruct k; try discriminate; destruct o; try discriminate;
    destruct args as [|t [|x [|y [|]]]]; try discriminate; rewrite andb_true_iff; intros [Home Ok];
    destruct (locate rc t) as [r|] eqn:T; try discriminate;
    destruct (locate rc x) as [p|] eqn:X; try discriminate; destruct (locate rc y) as [q|] eqn:Y; try discriminate.
  - exists true,t,x,y,r,p,q. repeat split; assumption.
  - exists false,t,x,y,r,p,q. repeat split; assumption.
Qed.

Lemma condition_load {rt code} (a : addresses rt code) c lo l rc t r u :
  locate rc t = Some r -> allowed rc c (lc_mem l) u S32 r ->
  moves a c lo l u (rload rc t W "d") (set_reg S64 RDX (read_input S32 r u) u).
Proof.
  intros E Access. unfold locate in E. destruct t as [n|i|]; try discriminate.
  - unfold rload. cbn [class_half]. rewrite <- (input_range S32 r u), <- (zero_upper true).
    destruct (nm_find n _) as [q|].
    + injection E as <-. rewrite input_range. eapply decoded_move with (i:=IMov S32 (SReg (home_register q)) RDX);
        [auto|destruct q; reflexivity|intros; discriminate|reflexivity].
    + unfold with_slot. destruct (slot _ _) as [off|]; try discriminate. injection E as <-. rewrite input_range.
      destruct Access as [entry Access]. exact (read_slot a c lo l rc entry off true "rdx" "edx" RDX u Access eq_refl eq_refl).
  - injection E as <-. exact (constant a c lo l u i true "rdx" "edx" RDX eq_refl eq_refl).
Qed.

Lemma choose_pair {rt code} (a : addresses rt code) u :
  sequence a pair u (fun w => unchanged u w RAX /\ regs w RAX =
    if get_reg S32 RDX u =? 0 then regs u RAX else get_reg S64 RCX u).
Proof.
  split; [reflexivity|]. exists (fun h s => set_flags h (logic_flags S32 (get_reg S32 RDX s)) s).
  split.
  { eapply ordinary_register with (i:=IBinary BTest S32 (SReg RDX) RDX); try reflexivity.
    intros h s. change (Amd64Step.Next (set_flags h (logic_flags S32
      (Z.land (get_reg S32 RDX s) (get_reg S32 RDX s))) s) =
      Amd64Step.Next (set_flags h (logic_flags S32 (get_reg S32 RDX s)) s)). now rewrite Z.land_diag. }
  intro h. split; [reflexivity|]. exists (fun _ s => if condition_holds CondNE (flags s)
    then set_reg S64 RAX (get_reg S64 RCX s) s else s).
  split.
  { eapply ordinary_register with (i:=ICmov CondNE RCX RAX); try reflexivity.
    intros k s. destruct (condition_holds _ _); reflexivity. }
  intro k. cbn [sequence condition_holds set_flags flags logic_flags].
  destruct (get_reg S32 RDX u =? 0); cbn [negb]; repeat split; try reflexivity.
  - intros. rewrite get_set_reg_other by assumption. reflexivity.
  - rewrite regs_set_reg_64,wrap_small by apply get_reg_range. reflexivity.
Qed.

Lemma run_core {rt code} (a : addresses rt code) c lo l rc half t x y r p q dst u :
  locate rc t = Some r -> locate rc x = Some p -> locate rc y = Some q ->
  allowed rc c (lc_mem l) u S32 r -> allowed rc c (lc_mem l) u (width half) p ->
  allowed rc c (lc_mem l) u (width half) q ->
  let z := width half in let result := if read_input S32 r u =? 0 then read_input z q u else read_input z p u in
  core rc half t x y dst <> [] /\ trace a c lo l (core rc half t x y dst) u (delivered u (target_reg dst) result).
Proof.
  intros T X Y Test Left Right z result. unfold core.
  set (v := set_reg S64 RAX (read_input z q u) u).
  set (s := set_reg S64 RCX (read_input z p u) v).
  set (w := set_reg S64 RDX (read_input S32 r u) s).
  pose proof (stage_operand a c lo l rc y q half "a" RAX u Y Right (or_introl (conj eq_refl eq_refl))) as First.
  split; [intro E; apply app_eq_nil in E as [E _]; destruct First as (op & suf & args & Eq & _); congruence|].
  eapply trace_app with (mid:=eq v); [eapply trace_move; [exact First|reflexivity]|]. intros mid <-.
  destruct (after_stage rc c (lc_mem l) u z p RAX (read_input z q u) (or_introl eq_refl) Left) as [A Same].
  pose proof (stage_operand a c lo l rc x p half "c" RCX v X A (or_intror (conj eq_refl eq_refl))) as Second.
  fold v in Same. unfold z in Same. rewrite Same in Second.
  eapply trace_app with (mid:=eq s); [eapply trace_move; [exact Second|reflexivity]|]. intros mid <-.
  destruct (after_stage rc c (lc_mem l) u S32 r RAX (read_input z q u) (or_introl eq_refl) Test) as [B R].
  destruct (after_stage rc c (lc_mem l) v S32 r RCX (read_input z p u) (or_intror eq_refl) B) as [C S].
  pose proof (condition_load a c lo l rc t r s T C) as Third. fold v in R. fold s in S. rewrite S,R in Third.
  eapply trace_app with (mid:=eq w); [eapply trace_move; [exact Third|reflexivity]|]. intros mid <-.
  eapply trace_app; [apply trace_register,choose_pair|]. intros out [(Bytes & Map & Other) Value].
  apply deliver_rax.
  - unfold result. destruct (_ =? _); apply input_range.
  - split.
    + split; [exact Bytes|]. split; [exact Map|]. intros g Obs Ne. rewrite Other by assumption.
      unfold w,s,v. rewrite !get_set_reg_other; try reflexivity; destruct Obs as [->|[->|[h ->]]]; try discriminate; destruct h; discriminate.
    + rewrite Value. unfold w,s,v,result. rewrite get_set_reg_same,input_range by (cbn; lia).
      rewrite regs_set_reg_other,regs_set_reg_other,regs_set_reg_64,get_set_reg_other,get_set_reg_same by (try discriminate; cbn; lia).
      assert (Wide : forall src, wrap S64 (read_input z src u) = read_input z src u).
      { intro src. rewrite <- (input_range z src u). apply wrap_wider. destruct half; cbn; lia. }
      now rewrite !Wide.
Qed.

Lemma stays {rt outputs} {a : addresses rt (output_lines outputs)} (route : routing a) :
  forall x, family x = true -> stays_on route (emitted x).
Proof.
  apply let_stays. intros rc d k op args Ok.
  destruct (shape _ _ _ _ _ Ok) as (half & t & x & y & r & p & q & -> & -> & -> & _).
  destruct half; reflexivity.
Qed.

Lemma form outputs md item ord eb off idx d k o args :
  action item = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
  accepts (context item) d k o args = true -> scalar_class k /\ resumes outputs md item = [].
Proof.
    intros Act Ok.
    destruct (shape _ _ _ _ _ Ok) as (half & t & x & y & r & p & q & -> & -> & -> & _).
    split; [left; destruct half; auto|]. apply no_resumes. unfold emitted. rewrite Act,lines.
    unfold core. repeat rewrite Forall_app. repeat split; try apply stage_form.
    + apply (stage_form _ _ _ true).
    + repeat constructor.
    + destruct (nm_find d _); repeat constructor.
    + unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
Qed.

(** Only the final move or spill advances the IR. The condition may
    itself come from a long temporary, so we read it at class W. *)
Lemma local_step md {rt code} (a : addresses rt code) ge contract c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u :
  let sy := Abi.module_symbols md in let lo := layout_of md in let pm := lo_place lo f in
  prepared_insts locs = [] -> accepts rc d k o args = true -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  (has_location rc d = true -> integer_destination pm rc c entry m u d) ->
  (forall classes n t, op_arg_classes o k = Some classes -> In (Tmp n,t) (combine args classes) ->
    scalar_class t -> has_location rc n = true -> integer_input ge pm rc c entry m st u n t) ->
  let i := Let d k o args in let ls := reinst_lines rc b (EPlain idx (PInst (FPlain i))) in
  ls <> [] /\ private_impl contract md c entry a ge lo ls
    (cursor f st locals cs b (i::locs ++ rest) j m fuel) u (after_let f locals cs b rest j m fuel).
Proof.
    intros sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (shape _ _ _ _ _ Ok) as (half & t & x & y & r & p & q & -> & -> & -> & Loc & T & X & Y).
    specialize (Input [W;int_class half;int_class half]).
    assert (K : int_class half = W \/ int_class half = L) by (destruct half; auto).
    destruct (operand_value rc t r ge pm st c entry m u true T) as [Test A].
    { intros n E. subst t. exact (Input n W eq_refl (or_introl eq_refl) (or_introl (or_introl eq_refl))). }
    destruct (operand_value rc x p ge pm st c entry m u half X) as [Left B].
    { intros n E. subst x. exact (Input n _ eq_refl (or_intror (or_introl eq_refl)) (or_introl K)). }
    destruct (operand_value rc y q ge pm st c entry m u half Y) as [Right C].
    { intros n E. subst y. exact (Input n _ eq_refl (or_intror (or_intror (or_introl eq_refl))) (or_introl K)). }
    destruct (run_core a c lo (cursor f st locals cs b (Let d (int_class half) Select [t;x;y]::locs ++ rest) j m fuel)
      rc half t x y r p q (nm_find d (rc_reg rc)) u T X Y Test Left Right) as [Nonempty Run].
    cbn zeta. rewrite lines. split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|].
    refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d (int_class half) _ _ u _ _
      Skip Plan Context (or_introl K) Member Unique (Home Loc) _ _ Nonempty Run).
    + replace (integer_size (int_class half)) with (width half) by (destruct half; reflexivity).
      destruct (_ =? _); apply input_range.
    + unfold pm,lo in *. destruct half; cbn -[value_x view lo_place read_input] in A,B,C |- *; rewrite A,B,C; reflexivity.
Qed.

Theorem run_by {allow_locals : bool} {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect}
    w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) family.
Proof.
  intros V Plain Keep Built Typed.
  exact (run_let_homes_by w md outputs a ge route accepts (stays route) V Plain Keep Built Typed
    (form outputs md) (local_step md a ge result)).
Qed.
