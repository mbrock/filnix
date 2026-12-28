(** A shift uses only five or six bits of its count. The emitter
    masks a literal itself and leaves the processor to mask a register.
    Neither path depends on the upper bits of a word home or on a
    [[capability]] for the integer being shifted. *)

From Stdlib Require Import List String ZArith Relations Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditCompiler Amd64AllocatedHome
  Amd64StaticUsesLines Amd64File Located Gimso SelectRep SelectFile SelectFragment SelectMoves
  SelectDriver SelectInv SelectCompare Fuse Amd64Compiled LocatedAllocation LocatedTyped SelectLet SelectALU.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition shift_op kind := match kind with ShiftLeft => Shl | ShiftRight => Shr | ShiftSigned => Sar end.
Definition shift_name kind := match kind with ShiftLeft => "shl" | ShiftRight => "shr" | ShiftSigned => "sar" end.
Definition count half y := y mod size_bits (width half).
Definition shifted kind half x n :=
  let z := width half in let p := 2 ^ n in
  match kind with
  | ShiftLeft => wrap z (x*p) | ShiftRight => x/p | ShiftSigned => wrap z (signed_at z x / p) end.

Lemma count_small half y : 0 <= count half y < size_bits (width half).
Proof. apply Z.mod_pos_bound. destruct half; cbn; lia. Qed.

Lemma count_mask half y : count half (wrap S8 y) = count half y /\ count half (wrap S32 y) = count half y.
Proof.
  unfold count,wrap. destruct half; split; apply Z.mod_mod_divide; apply Z.mod_divide; cbn; congruence.
Qed.

Lemma shift_range kind half x n : wrap (width half) x = x -> 0 <= n ->
  wrap (width half) (shifted kind half x n) = shifted kind half x n.
Proof.
  intros X N. destruct kind; cbn [shifted]; try apply wrap_wrap.
  pose proof (wrap_range (width half) x) as R. rewrite X in R.
  assert (0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia). apply wrap_small. split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; nia.
Qed.

Definition shifting kind half n r := match kind with
  | ShiftLeft => IShift true (width half) n r | ShiftRight => IShift false (width half) n r
  | ShiftSigned => ISar (width half) n r end.

Definition shift_effect kind half n r h u :=
  match Amd64Step.step h (shifting kind half n r) u with Amd64Step.Next v => v | _ => u end.

Lemma shift_result kind half n r h u :
  exists eff, shift_effect kind half n r h u = set_flags h eff (set_reg (width half) r
    (shifted kind half (get_reg (width half) r u) (count half n)) u).
Proof.
  pose proof (count_small half n) as N. unfold count in *. destruct kind,half;
    cbn [shift_effect shifting shifted width Amd64Step.step] in *;
    rewrite ?Z.shiftl_mul_pow2, ?Z.shiftr_div_pow2 by lia; eexists; reflexivity.
Qed.

Lemma immediate_shift {rt code} (a : addresses rt code) kind half dst n : 0 <= n < 256 ->
  register_line a (ins (shift_name kind) (class_suffix half) [imm n;reg (hreg_at dst half)])
    (shift_effect kind half n (home_register dst)).
Proof.
  intro N. assert (Fit : (0 <=? n) && (n <? 256) = true) by (rewrite andb_true_iff,Z.leb_le,Z.ltb_lt; lia).
  apply andb_true_iff in Fit as [Lo Hi].
  apply ordinary_register with (i:=shifting kind half n (home_register dst));
    destruct kind,half; try reflexivity; destruct dst; lazy -[Z.leb Z.ltb]; now rewrite Lo,Hi.
Qed.

Lemma cl_shift {rt code} (a : addresses rt code) kind half dst :
  register_line a (ins (shift_name kind) (class_suffix half) [reg "cl";reg (hreg_at dst half)])
    (fun h u => shift_effect kind half (get_reg S8 RCX u) (home_register dst) h u).
Proof.
  assert (D : file_decode code (ins (shift_name kind) (class_suffix half) [reg "cl";reg (hreg_at dst half)]) =
    Some (Extra (ShiftCL kind half (home_register dst)))) by (destruct kind,half,dst; reflexivity).
  split.
  - intros. eexists. split; [exact D|]. intros p n need T. discriminate.
  - intros h pc u. rewrite (extra_decoded a _ _ _ _ _ D). destruct kind,half; split; reflexivity.
Qed.

Definition chosen_shift o := match o with
  | Shl => Some ShiftLeft | Shr => Some ShiftRight | Sar => Some ShiftSigned | _ => None end.
Definition count_source rc half y := match y with
  | Tmp n => option_map (fun r => SReg (home_register r)) (nm_find n (rc_reg rc))
  | Const i => if count half i =? 0 then None else Some (SImm i)
  | _ => None end.
Definition shift_ok rc d k o args := match k,chosen_shift o,args with
  | (W|L),Some _,[Tmp n;y] =>
    match nm_find n (rc_reg rc), nm_find d (rc_reg rc), count_source rc (match k with W => true | _ => false end) y with
    | Some _,Some _,Some _ => true | _,_,_ => false end
  | _,_,_ => false end.
Definition fam_shift := let_family shift_ok.

Lemma shift_shape rc d k o args : shift_ok rc d k o args = true ->
  exists half kind n y x dst src, k = int_class half /\ o = shift_op kind /\ args = [Tmp n;y] /\
    nm_find n (rc_reg rc) = Some x /\ nm_find d (rc_reg rc) = Some dst /\ count_source rc half y = Some src.
Proof.
  unfold shift_ok. destruct (chosen_shift o) as [kind|] eqn:S; [|destruct k; discriminate].
  assert (o = shift_op kind) by (destruct o; try discriminate; injection S as <-; reflexivity). subst o.
  destruct k; try discriminate; destruct args as [|[n| |] [|y [|]]]; try discriminate;
    destruct (nm_find n _) as [x|] eqn:X; try discriminate; destruct (nm_find d _) as [dst|]; try discriminate.
  - destruct (count_source rc true y) as [src|] eqn:C; [|discriminate].
    intros _. exists true,kind,n,y,x,dst,src. repeat split; assumption.
  - destruct (count_source rc false y) as [src|] eqn:C; [|discriminate].
    intros _. exists false,kind,n,y,x,dst,src. repeat split; assumption.
Qed.

Lemma shifted_result kind half dst h u v n : unchanged u v dst ->
  delivered u dst (shifted kind half (get_reg (width half) dst v) (count half n))
    (shift_effect kind half n dst h v).
Proof.
  intro Keep. destruct (shift_result kind half n dst h v) as [eff ->].
  pose proof (delivered_flags half dst v u h eff
    (shifted kind half (get_reg (width half) dst v) (count half n)) Keep) as Done.
  rewrite shift_range in Done by (apply wrap_wrap || apply count_small). exact Done.
Qed.

Lemma shift_sequence {rt code} (a : addresses rt code) rc b idx d half kind n y x dst src u :
  nm_find n (rc_reg rc) = Some x -> nm_find d (rc_reg rc) = Some dst -> count_source rc half y = Some src ->
  let z := width half in let r := home_register dst in
  let lines := reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (int_class half) (shift_op kind) [Tmp n;y])))) in
  lines <> [] /\ sequence a lines u (delivered u r
    (shifted kind half (get_reg z (home_register x) u) (count half (source_value S32 src u)))).
Proof.
  intros X D Y z r lines.
  assert (E : lines = rshift_into rc (shift_name kind) half (Tmp n) y (hreg64 dst) (hreg32 dst))
    by (unfold lines,reinst_lines,rpinst_lines,rlet_lines; destruct kind,half; rewrite D; reflexivity).
  rewrite E. unfold count_source in Y. destruct y as [m|i|]; try discriminate.
  - destruct (nm_find m _) as [q|] eqn:Q; try discriminate. injection Y as <-.
    unfold rshift_into,rload. cbn [class_half]. rewrite Q. split; [discriminate|].
    split; [reflexivity|]. exists (fun _ v => set_reg S32 RCX (get_reg S32 (home_register q) v) v). split.
    + apply ordinary_register with (i:=IMov S32 (SReg (home_register q)) RCX); try reflexivity. destruct q; reflexivity.
    + intro h. apply (move_first a _ _ _ _ _ _ _ _ X). intros v (B & M & O) Left Other.
      split; [destruct kind; reflexivity|]. eexists. split; [exact (cl_shift a kind half dst)|]. intro h'.
      assert (Keep : unchanged u v r).
      { split; [exact B|]. split; [exact M|]. intros s Obs Ne. rewrite O by assumption.
        apply get_set_reg_other. destruct Obs as [->|[->|[g ->]]]; try discriminate. destruct g; discriminate. }
      pose proof (shifted_result kind half r h' u v (get_reg S8 RCX v) Keep) as Done.
      assert (Low : count half (get_reg S8 RCX v) = count half (get_reg S32 (home_register q) u)).
      { replace (get_reg S8 RCX v) with (wrap S8 (get_reg z RCX v)) by
          (unfold get_reg,z; rewrite wrap_narrower by (destruct half; cbn; lia); reflexivity).
        unfold z. rewrite Other by (destruct dst; discriminate).
        unfold get_reg at 1. rewrite wrap_narrower by (destruct half; cbn; lia).
        change (count half (get_reg S8 RCX (set_reg S32 RCX (get_reg S32 (home_register q) u) u)) =
          count half (get_reg S32 (home_register q) u)).
        rewrite get_set_reg_same by (cbn; lia). apply count_mask. }
      unfold r in Done. rewrite Left,Low,get_set_reg_other in Done by (destruct x; discriminate). exact Done.
  - destruct (count half i =? 0) eqn:Nz; try discriminate. injection Y as <-.
    unfold rshift_into.
    replace (i mod (if half then 32 else 64)) with (count half i) by (destruct half; reflexivity).
    rewrite Nz. split; [intro Eq; apply app_eq_nil in Eq; discriminate (proj2 Eq)|].
    apply (move_first a _ _ _ _ _ _ _ _ X). intros v Keep Left Other.
    assert (Fit : 0 <= count half i < 256) by (pose proof (count_small half i); destruct half; cbn [width size_bits] in *; lia).
    split; [destruct kind; reflexivity|]. eexists. split; [exact (immediate_shift a kind half dst _ Fit)|]. intro h.
    pose proof (shifted_result kind half _ h u v (count half i) Keep) as Done.
    assert (Twice : count half (count half i) = count half i) by (apply Z.mod_small,count_small).
    rewrite Left,Twice in Done. cbn [source_value]. rewrite (proj2 (count_mask half i)). exact Done.
Qed.

(** The entry proof reserves every spill slot. The shared site rule
    uses that fact when it recovers each operand at its own width. *)
Definition reserved_slots w md outputs {rt} (a : addresses rt (output_lines outputs)) ge :=
  forall x c l pc u n k d, In x (items md) -> inv w md outputs a ge c l pc u ->
    lf_fn (lc_frame l) = fn x -> lc_callers l = [] ->
    let pm := allocated_placement (fn x) (lowered x) (context x) in
    In (n,k) (pm_temps pm) -> occupies pm n k (HSlot d) -> slot_ok (context x) (call_machine c) u d.

Theorem run_shift w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  reserved_slots w md outputs a ge -> run_family w md outputs a ge hs fam_shift.
Proof.
  intros V Plain Keep Built Typed Slots. apply (run_let_homes w md outputs a ge hs _ V Plain Keep Built Typed Slots).
  - intros item ord eb off idx d k o args Act Ok.
    destruct (shift_shape _ _ _ _ _ Ok) as (half & kind & n & y & x & dst & src & -> & -> & -> & X & D & Y).
    split; [destruct half; auto|]. apply no_resumes. unfold emitted. rewrite Act.
    exact (sequence_no_calls a _ _ _ (proj2 (shift_sequence a _ (eb_label eb) idx _ _ kind _ _ _ _ _
      (mkMachine (fun _ => 0) (fun _ => false) (fun _ => 0) (fun _ => false)) X D Y))).
  - intros c pl rc idx f st locals b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (shift_shape _ _ _ _ _ Ok) as (half & kind & n & y & x & dst & src & -> & -> & -> & X & D & Y).
    specialize (Home ltac:(unfold has_location; now rewrite D)). unfold integer_destination in Home. rewrite D in Home.
    destruct Home as [Place Saved].
    specialize (Input [int_class half;W]).
    assert (Classes : op_arg_classes (shift_op kind) (int_class half) = Some [int_class half;W]) by (destruct kind; reflexivity).
    assert (K : int_class half = W \/ int_class half = L) by (destruct half; auto).
    pose proof (Input n _ Classes (or_introl eq_refl) K ltac:(unfold has_location; now rewrite X)) as Left.
    unfold integer_input in Left. rewrite X in Left.
    assert (Right : value_x ge (view pm st) W y = Some (WInt (source_value S32 src u))).
    { unfold count_source in Y. destruct y as [q|i|]; try discriminate.
      - destruct (nm_find q _) as [r|] eqn:R; try discriminate. injection Y as <-.
        specialize (Input q W Classes (or_intror (or_introl eq_refl)) (or_introl eq_refl)
          ltac:(unfold has_location; now rewrite R)). unfold integer_input in Input. now rewrite R in Input.
      - destruct (count half i =? 0); try discriminate. injection Y as <-. reflexivity. }
    destruct (shift_sequence a _ b idx _ _ kind _ _ _ _ _ u X D Y) as [Nonempty Seq].
    split; [exact Nonempty|].
    refine (finish_sequence a md c ge pl rc f st locals [] b locs rest j m fuel d (int_class half) _ _ u dst _ _
      Skip Plan Context K Member Unique Place Saved _ _ Nonempty Seq).
    + replace (integer_size (int_class half)) with (width half) by (destruct half; reflexivity).
      apply shift_range; [apply wrap_wrap|apply count_small].
    + unfold pm,lo in *. destruct kind,half;
        cbn -[value_x view lo_place get_reg source_value] in Left,Right |- *; rewrite Left,Right; reflexivity.
Qed.

Module CountExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "shift"(L %"x", W %"n") -> (RClass W) {
  @"entry": %"a" : L = Sar %"x", %"n";
            %"b" : L = Shr %"a", #67;
            %"c" : W = Shl %"b", %"b" => ret %"c"
} }].
End CountExample.

Example selected_shifts : Validate.valid CountExample.program = Some true /\
  match force_pieces (module_code_allocated CountExample.program) with Some _ => True | None => False end /\
  List.length (filter fam_shift (items CountExample.program)) = 3%nat.
Proof. vm_compute. repeat split. Qed.
