(** A copy can disappear when the allocator assigns both names to
    the same register. A 32-bit copy also clears the high bits, so
    the source must already have zero high bits if we omit the move. *)

From Stdlib Require Import List String ZArith Relations Operators_Properties Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Survives
  Amd64StaticUsesLines Amd64AllocatedHome Amd64NativeHeap Located LocatedAllocation
  Gimso SelectHeap SelectRep Amd64File SelectFragment Amd64Procedure
  Amd64AuditDecode Amd64AuditDecodeProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition at_inst f st locals b rest j m fuel :=
  mkLConfig (mkLFrame f st locals None (Exec b rest j)) [] m fuel.

(** A copy writes only the destination binding. When two names share
    its register, the located store already has the new value. *)
Lemma copy_step ge lo f st st' locals b rest j m fuel d k src x :
  let pm := lo_place lo f in
  (k = W \/ k = L) -> value_x ge (view pm st) k src = Some (WInt x) ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  read_temp pm st' d k = Some (WInt x) -> changes st st' (pm_home pm d) ->
  lstep ge lo (at_inst f st locals b (Let d k Copy [src] :: rest) j m fuel)
              (at_inst f st' locals b rest j m fuel).
Proof.
  intros pm Width Value Member Unique Read Other.
  eapply lstep_local with (s0 := st) (s1 := st) (s2 := st')
    (c' := mkConfig (Semantics.mkFrame f (put d (WInt x) (view pm st)) locals None (Exec b rest j)) [] m fuel);
    try apply loses_same; try reflexivity.
  - apply step_next. unfold pm in Value. destruct Width as [->| ->];
      cbn -[value_x view]; rewrite Value; reflexivity.
  - change (writes pm [d] (view pm st) (put d (WInt x) (view pm st)) st st').
    split; [|intros h Free; apply Other; intro Eq; exact (Free d k Member (or_introl (or_introl eq_refl)) (or_introl Eq))].
    intros n t InT Write. rewrite lookup_put_name in *.
    destruct (name_eqb n d) eqn:Eq.
    + apply name_eqb_true in Eq. subst n. now rewrite (Unique t InT).
    + apply name_eqb_false in Eq. destruct Write as [[->|[]]|Changed]; congruence.
Qed.

Theorem coalesced_copy md c {rt code} (addrs : addresses rt code) ge rc idx f st locals b rest j m fuel d k src x u r :
  let lo := allocated_layout (Abi.module_symbols md) in
  let pm := lo_place lo f in
  (k = L \/ k = W /\ temp_is_w rc src = true) ->
  nm_find src (rc_reg rc) = Some r -> nm_find d (rc_reg rc) = Some r ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  value_x ge (view pm st) k (Tmp src) = Some (WInt x) ->
  pm_home pm src = pm_home pm d -> st (pm_home pm src) = CWord (WInt x) ->
  let i := Let d k Copy [Tmp src] in
  implements md c addrs ge lo (reinst_lines rc b (EPlain idx (PInst (FPlain i))))
    (at_inst f st locals b (i::rest) j m fuel) u
    (fun dst l => dst = None /\ l = at_inst f st locals b rest j m fuel).
Proof.
  intros lo pm Width Src Dst Member Unique Value Shared Cell i.
  assert (Empty : reinst_lines rc b (EPlain idx (PInst (FPlain i))) = []).
  { unfold i. destruct Width as [->|[-> Half]]; unfold reinst_lines, rpinst_lines, rlet_lines;
      rewrite Dst; unfold rint_op_into, rload_into; rewrite Src, String.eqb_refl;
      try rewrite Half; reflexivity. }
  rewrite Empty. intros _ Rep. exists (at_inst f st locals b rest j m fuel). split.
  - apply rt_step. eapply copy_step; [tauto|exact Value|exact Member|exact Unique| |intros h Ne; reflexivity].
    change (read_temp pm st d k = Some (WInt x)). rewrite Shared in Cell.
    destruct Width as [->|[-> _]]; unfold read_temp; now rewrite Cell.
  - split; [auto|exact Rep].
Qed.

(** ## Register moves

    A 32-bit move clears the high bits even if the source and
    destination coincide. The file decoder and the IR must agree
    about which bits survive the move. *)
Lemma move_step {rt code} (addrs : addresses rt code) pc h (half : bool) a r u :
  let z := if half then S32 else S64 in
  let line := ins "mov" (class_suffix half) [reg (hreg_at a half); reg (hreg_at r half)] in
  file_decode code line = Some (Basic (Ordinary (Amd64Step.IMov z (Amd64Step.SReg (home_register a)) (home_register r)))) /\
  file_step addrs h pc line u = Some (Go (S pc),
    set_reg S64 (home_register r) (get_reg z (home_register a) u) u).
Proof.
  intros z line.
  assert (Decode : audit_decode line = Some (Ordinary (Amd64Step.IMov z (Amd64Step.SReg (home_register a)) (home_register r)))).
  { destruct half, a, r; reflexivity. }
  split.
  - change (file_decode code line) with (option_map Basic (audit_decode line)). now rewrite Decode.
  - unfold file_step. rewrite (eq_refl : local_call code line = None), (eq_refl : is_ret line = false).
    change (helper_form line) with line.
    rewrite (audit_decode_sound _ _ _ _ _ Decode).
    destruct half; [|reflexivity].
    assert (Eq : forall x, set_reg S32 (home_register r) (wrap S32 x) u =
                            set_reg S64 (home_register r) (wrap S32 x) u).
    { intro x. unfold set_reg. cbn [merge_reg]. rewrite wrap_wrap, wrap_wider by (cbn; lia). reflexivity. }
    change (Some (Go (S pc), set_reg S32 (home_register r) (wrap S32 (regs u (home_register a))) u) =
            Some (Go (S pc), set_reg S64 (home_register r) (wrap S32 (regs u (home_register a))) u)).
    now rewrite Eq.
Qed.

Theorem register_copy md c {rt code} (addrs : addresses rt code) ge pl rc idx f st locals b rest j m fuel
    d (half : bool) src u a r :
  let sy := Abi.module_symbols md in let lo := allocated_layout sy in let pm := lo_place lo f in
  let k := if half then W else L in let z := if half then S32 else S64 in
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  nm_find src (rc_reg rc) = Some a -> nm_find d (rc_reg rc) = Some r ->
  (String.eqb (hreg64 a) (hreg64 r) && (negb half || temp_is_w rc src))%bool = false ->
  In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
  pm_home pm d = HReg r -> (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc)) ->
  lookup src (view pm st) = Some (WInt (get_reg S64 (home_register a) u)) ->
  let i := Let d k Copy [Tmp src] in
  implements md c addrs ge lo (reinst_lines rc b (EPlain idx (PInst (FPlain i))))
    (at_inst f st locals b (i::rest) j m fuel) u
    (fun dst l => dst = None /\ exists st', l = at_inst f st' locals b rest j m fuel).
Proof.
  intros sy lo pm k z Plan Context Src Dst Move Member Unique Home Saved Input i.
  assert (Lines : reinst_lines rc b (EPlain idx (PInst (FPlain i))) =
    [ins "mov" (class_suffix half) [reg (hreg_at a half);reg (hreg_at r half)]]).
  { unfold i, k. destruct half; unfold reinst_lines, rpinst_lines, rlet_lines;
      rewrite Dst; unfold rint_op_into, rload_into; rewrite Src; cbn [class_half] in *;
      rewrite Move; reflexivity. }
  rewrite Lines. intros _ (_ & pl' & rc' & ro & Plan' & Context' & Body) end_at pc Here.
  change (Abi.lower_function sy f = Some pl') in Plan'. rewrite Plan in Plan'. injection Plan' as <-.
  change (allocated_context sy f pl = Some rc') in Context'. rewrite Context in Context'. injection Context' as <-.
  split.
  - eexists. split; [exact (proj1 (move_step addrs pc (fun _ => false) half a r u))|].
    intros p n need Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. rewrite (proj2 (move_step addrs pc h half a r u)).
    set (x := get_reg z (home_register a) u).
    set (st' := fun h => match h with HReg q => if hreg_eqb q r then CWord (WInt x) else st h | _ => st h end).
    assert (Other : changes st st' (HReg r)).
    { intros [q| |] Ne; try reflexivity. destruct q,r; try reflexivity; congruence. }
    assert (Cell : st' (HReg r) = CWord (WInt x)) by (unfold st'; destruct r; reflexivity).
    exists (at_inst f st' locals b rest j m fuel). split.
    + apply rt_step. apply copy_step with (x:=x).
      * unfold k. destruct half; auto.
      * change (value_x ge (view pm st) k (Tmp src) = Some (WInt x)). unfold value_x. rewrite Input.
        destruct half; change (Some (WInt (wrap z (wrap S64 (regs u (home_register a))))) = Some (WInt x));
          rewrite wrap_narrower by (unfold z; cbn; lia); reflexivity.
      * exact Member.
      * exact Unique.
      * change (read_temp pm st' d k = Some (WInt x)). unfold k. destruct half; unfold read_temp; now rewrite Home, Cell.
      * change (changes st st' (pm_home pm d)). now rewrite Home.
    + left. split; [reflexivity|]. split; [split; [reflexivity|now exists st']|].
      split; [reflexivity|]. exists pl, rc, ro. split; [exact Plan|]. split; [exact Context|].
      refine (register_write pm rc (call_machine c) m ro _ st u st' r x Body Other _ Saved).
      rewrite Cell. unfold encodes, x, get_reg.
      apply wrap_wider. unfold z. destruct half; cbn; lia.
Qed.

(** ## Why the high bits matter

    The following validated function has one copy and one return.
    Both names occupy R10. The prologue clears the high bits, but
    the physical home relation alone does not record that fact. *)
Module ExampleCopy.
Import IRNotation.
Definition cp := ir_fn{ "export" "cp"(W %"x") -> (RClass W) {
  @"entry": %"d" : W = Copy %"x" => ret %"d"
} }.
Definition instruction := ir{ %"d" : W = Copy %"x" }.
End ExampleCopy.
Import ExampleCopy.
Local Definition sy := Abi.module_symbols [IFunc cp].
Local Definition pm := function_placement sy cp.
Local Definition source := TAtom "x".
Local Definition dest := TAtom "d".
Local Definition high := 4294967297.
Local Definition cells : store := fun _ => CWord (WInt high).
Local Definition memory := mkMem (fun _ => 0) [] (fun _ => CNone).
Local Definition entry := mkMachine (fun r => match r with RSP => 4096 | _ => 0 end)
  (fun _ => false) (fun _ => 0) (fun _ => true).
Local Definition current := mkMachine (fun r => match r with
  | RSP => 4056 | RBP => 4088 | R10 => high | _ => 0 end) (flags entry) (bytes entry) (mapped entry).

Example erased : Validate.valid [IFunc cp] = Some true /\
  match Abi.lower_function sy cp with
  | Some pl => match allocated_context sy cp pl, allocated_blocks pl with
    | Some rc, [eb] => eb_insts eb = [EPlain 0 (PInst (FPlain instruction))] /\
      reinst_lines rc (eb_label eb) (EPlain 0 (PInst (FPlain instruction))) = [] /\
      rc_framed rc = false /\ rc_saves rc = [] /\ depth rc = 32 /\ slot (rc_cx rc) KThread = Some 8
    | _, _ => False end
  | None => False end.
Proof. vm_compute. repeat split. Qed.

Lemma copy_homes : pm_temps pm = [(source,W);(dest,W)] /\
    pm_home pm source = HReg HR10 /\ pm_home pm dest = HReg HR10.
Proof. vm_compute. auto. Qed.

Example high_bits_allowed : represents [IFunc cp] entry
  (at_inst cp cells [] (TAtom "entry") [instruction] (JRet (Tmp dest)) memory (-2)) current.
Proof.
  destruct erased as [_ Shape].
  destruct (Abi.lower_function sy cp) as [pl|] eqn:Plan; [|contradiction].
  destruct (allocated_context sy cp pl) as [rc|] eqn:Context; [|contradiction].
  destruct (allocated_blocks pl) as [|eb [|e more]]; try contradiction.
  destruct Shape as (_ & _ & Link & Saves & Size & ThreadSlot).
  split; [reflexivity|]. exists pl,rc,(fun _ => false). split; [exact Plan|]. split; [exact Context|].
  change (body pm rc entry memory (fun _ => false) (arrays_of entry) cells current).
  destruct copy_homes as (Temps & Src & Dst). constructor.
  - constructor; intros; discriminate.
  - unfold homes. rewrite Temps. intros n k h [Eq|[Eq|[]]] Here; injection Eq as <- <-;
      destruct Here as [->|[Bad _]]; try discriminate Bad.
    + rewrite Src. split; [auto|reflexivity].
    + rewrite Dst. split; [auto|reflexivity].
  - split; [reflexivity|]. split; [now rewrite Size|]. split; [now exists 8|]. split.
    + intros r [<-|[<-|[<-|[<-|[<-|[]]]]]] _; reflexivity.
    + unfold saved. rewrite ThreadSlot, Saves, Link.
      intros a x [[-> ->]|[[-> ->]|[(d & Eq & -> & ->)|[(r & d & [] & _)|[-> ->]]]]];
        try injection Eq as <-; reflexivity.
  - intros a _ b obj Bad. discriminate.
  - intros a x _ i _ b obj Bad. discriminate.
Qed.

(** The IR narrows the operand to one. The located write therefore
    requires one in R10, but the empty fragment leaves R10 unchanged.
    A cut invariant must constrain live W operands, since a dead W
    name can share its register with a live 64-bit temporary. *)
Theorem high_bits_break_copy ge :
  value_x ge (view pm cells) W (Tmp source) = Some (WInt 1) /\
  forall st' s2 s1 e, writes pm [dest] e (put dest (WInt 1) (view pm cells)) s1 s2 -> loses nothing s2 st' ->
    ~ represents [IFunc cp] entry
      (at_inst cp st' [] (TAtom "entry") [] (JRet (Tmp dest)) memory (-2)) current.
Proof.
  split; [reflexivity|]. intros st' s2 s1 e [Write _] After (_ & pl & rc & ro & _ & _ & State).
  change (body pm rc entry memory ro (arrays_of entry) st' current) in State.
  destruct copy_homes as (Temps & _ & Dst).
  assert (Member : In (dest,W) (pm_temps pm)) by (rewrite Temps; right; now left).
  specialize (Write dest W Member (or_introl (or_introl eq_refl))).
  change (read_temp pm s2 dest W = Some (WInt 1)) in Write.
  unfold read_temp in Write. rewrite Dst, <- (loses_nothing _ _ After) in Write.
  destruct State as [_ Homes _ _ _].
  destruct (Homes dest W (HReg HR10) Member (or_introl (eq_sym Dst))) as [_ Value].
  clear - Write Value. destruct (st' (HReg HR10)) as [x|]; [|discriminate Write].
  injection Write as ->. change (high = 1) in Value. discriminate Value.
Qed.

(** ## No other located path works

    The fragment permits any number of located steps. Zero steps
    leave the copy pending, and the return stops the IR after one
    step. We must therefore rule out every store that one step can
    produce, including the choices allowed by the loss sets. *)
Local Definition at_copy := at_inst cp cells [] (TAtom "entry") [instruction] (JRet (Tmp dest)) memory (-2).
Local Definition at_return st := at_inst cp st [] (TAtom "entry") [] (JRet (Tmp dest)) memory (-2).
Local Definition layout_cp := allocated_layout sy.

Lemma no_return_step ge st l : ~ lstep ge layout_cp (at_return st) l.
Proof.
  intro Step. destruct (lstep_underneath _ _ _ _ Step) as (s & c & _ & Run & _).
  change (step_rel ge (mkConfig (Semantics.mkFrame cp (view pm s) [] None
    (Exec (TAtom "entry") [] (JRet (Tmp dest)))) [] memory (-2)) c) in Run.
  clear - Run. revert Run. generalize (view pm s). intros e Run.
  inversion Run; subst; cbn -[value_x] in *; destruct (value_x ge e W (Tmp dest)); discriminate.
Qed.

Local Definition next_config := mkConfig (Semantics.mkFrame cp (put dest (WInt 1) (view pm cells))
  [] None (Exec (TAtom "entry") [] (JRet (Tmp dest)))) [] memory (-2).

(** The copy makes no call before reading its source. All homes
    therefore retain the values that determine the next IR state. *)
Lemma cp_next ge s c :
  (forall h, s h = cells h) ->
  step_rel ge (mkConfig (Semantics.mkFrame cp (view pm s) [] None
    (Exec (TAtom "entry") [instruction] (JRet (Tmp dest)))) [] memory (-2)) c -> c = next_config.
Proof.
  intros Same Run. assert (V : view pm s = view pm cells).
  { unfold view. rewrite (proj1 copy_homes). cbn [flat_map fst snd read_temp]. now rewrite !Same. }
  rewrite V in Run. assert (Next : step ge (mkConfig (Semantics.mkFrame cp (view pm cells) [] None
    (Exec (TAtom "entry") [instruction] (JRet (Tmp dest)))) [] memory (-2)) = Next next_config) by reflexivity.
  inversion Run; subst; congruence.
Qed.

(** Every located successor must encode the narrowed result. *)
Lemma copy_result ge l : lstep ge layout_cp at_copy l ->
  exists st, l = at_return st /\ ~ represents [IFunc cp] entry l current.
Proof.
  intros Step. inversion Step; subst;
    match goal with Run : step_rel _ _ _, Before : loses _ _ ?s |- _ =>
      assert (Same : forall h, s h = cells h) by (intro h; apply Before; intros [Bad _]; discriminate);
      pose proof (cp_next ge s _ Same Run) as Eq; subst c' end; [|discriminate].
  exists s3. split; [reflexivity|].
  match goal with Wt : writes _ _ ?e _ _ _, After : loses _ s2 s3 |- _ =>
    exact (proj2 (high_bits_break_copy ge) s3 s2 s1 e Wt After) end.
Qed.

(** The counterexample concerns the invariant at a cut. The actual
    prologue copies EDX into R10D, which rules out this starting state. *)
Theorem erased_not_implemented ge {rt code} (addrs : addresses rt code) c : call_machine c = entry ->
  ~ implements [IFunc cp] c addrs ge layout_cp [] at_copy current
    (fun dst l => dst = None /\ exists st, l = at_return st).
Proof.
  intros Entry Bad. specialize (Bad ltac:(intros x _; rewrite Entry; reflexivity)). rewrite Entry in Bad.
  destruct (Bad high_bits_allowed) as (l & Reach & (_ & st & Eq) & Rep).
  apply clos_rt_rt1n in Reach. inversion Reach; subst; [discriminate|].
  match goal with H : lstep _ _ _ _ |- _ => destruct (copy_result ge _ H) as (s & -> & Impossible) end.
  match goal with H : clos_refl_trans_1n _ _ _ _ |- _ => inversion H; subst end.
  - contradiction.
  - eapply no_return_step; eassumption.
Qed.
