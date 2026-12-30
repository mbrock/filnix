(** When either operand is a NaN, the processor sets the carry, zero
    and parity flags together. A test of the zero flag alone would
    mistake an unordered pair for equal values. We show how the
    compiler uses parity to recover the IR result without disturbing
    any live [[capability]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ieee Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import LocatedAllocation LocatedTyped Gimso SelectDriver SelectInv Fuse Amd64Compiled Amd64AuditCompiler.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome Amd64Xmm
  Amd64StaticUsesLines Amd64File Located SelectRep SelectFile SelectFragment SelectMoves SelectLet
  SelectCompare SelectALU SelectSpill SelectScratch SelectLanes SelectLanePair SelectDivide.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition predicate fc := match fc with
  | FEq => Eq | FNe => Ne | FLt => Lt | FLe => Le | FGt => Gt | FGe => Ge | FOrd => Ord | FUnord => Unord end.
Definition first_test fc := match fc with
  | FEq => CondE | FNe => CondNE | FLt => CondB | FLe => CondBE
  | FGt => CondA | FGe => CondAE | FOrd => CondNP | FUnord => CondP end.
Definition correction fc := match fc with
  | FEq | FLt | FLe => Some (CondNP,BAnd) | FNe => Some (CondP,BOr) | _ => None end.
Definition test_byte cc fl := if condition_holds cc fl then 1 else 0.
Definition corrected fc fl := let x := test_byte (first_test fc) fl in
  match correction fc with None => x | Some (cc,op) => binary_value op S8 x (test_byte cc fl) end.

Lemma common_order k x y : exists o, forall fc, ieee_compare k fc x y = if Ieee.condition fc o then 1 else 0.
Proof. unfold ieee_compare. destruct (Ieee.decode k x), (Ieee.decode k y). eexists. intro fc. reflexivity. Qed.

Lemma correct_predicate fc k x y v : corrected fc (flags (compare_lane k x y v)) = ieee_compare k fc x y.
Proof.
  destruct (common_order k x y) as [o E]. unfold compare_lane. cbn [flags]. rewrite !E.
  destruct fc,o; reflexivity.
Qed.

Lemma predicate_range fc k x y : wrap S32 (ieee_compare k fc x y) = ieee_compare k fc x y.
Proof. destruct (common_order k x y) as [o E]. rewrite E. destruct (Ieee.condition fc o); reflexivity. Qed.

Definition byte_effect op h v := let x := get_reg S8 RAX v in let y := get_reg S8 RCX v in
  set_flags h (binary_flags op S8 x y) (set_reg S8 RAX (binary_value op S8 x y) v).

Lemma parity_sequence {rt code} (a : addresses rt code) fc u v : unchanged u v RAX ->
  sequence a (float_condition (predicate fc)) v
    (fun w => unchanged u w RAX /\ get_reg S8 RAX w = corrected fc (flags v)).
Proof.
  intros (B & M & Other).
  assert (Small : forall cc fl, wrap S8 (test_byte cc fl) = test_byte cc fl)
    by (intros; unfold test_byte; destruct (condition_holds _ _); reflexivity).
  assert (Keep : forall x, unchanged u (set_reg S8 RAX x v) RAX).
  { intro x. split; [exact B|]. split; [exact M|]. intros r Obs Ne. rewrite get_set_reg_other by assumption. now apply Other. }
  destruct fc; split; try reflexivity.
  all: match goal with |- context [corrected ?f _] =>
    exists (fun _ w => set_reg S8 RAX (test_byte (first_test f) (flags w)) w); split;
      [apply ordinary_register with (i:=ISet (first_test f) RAX); reflexivity|intro h] end.
  all: try (split; [apply Keep|rewrite get_set_reg_same,Small by easy; reflexivity]).
  all: split; [reflexivity|].
  all: match goal with |- context [corrected ?f _] =>
    let cc := eval cbv in (match correction f with Some (cc,_) => cc | None => CondE end) in
    let op := eval cbv in (match correction f with Some (_,op) => op | None => BAnd end) in
    exists (fun _ w => set_reg S8 RCX (test_byte cc (flags w)) w); split;
    [apply ordinary_register with (i:=ISet cc RCX); reflexivity|intro h'];
    split; [reflexivity|]; exists (byte_effect op); split;
    [apply ordinary_register with (i:=IBinary op S8 (SReg RCX) RAX); reflexivity|intro h''] end.
  all: unfold byte_effect; split.
  all: try (split; [exact B|]; split; [exact M|]; intros r Obs Ne;
    rewrite get_reg_set_flags,!get_set_reg_other; try assumption; try (now apply Other);
    destruct Obs as [->|[->|[hr ->]]]; try discriminate; destruct hr; discriminate).
  all: rewrite get_reg_set_flags,get_set_reg_same,get_set_reg_other,!get_set_reg_same,!Small by easy;
    unfold corrected,test_byte; cbn [correction flags]; repeat destruct (condition_holds _ _); reflexivity.
Qed.

Definition parity_lines rc p fc x y dst := pair_load rc p x y ++
  [ins0 (if short p then "ucomiss" else "ucomisd") [reg "xmm1";reg "xmm0"]] ++
  float_condition (predicate fc) ++ [ins "movzb" "l" [reg "al";reg "eax"]] ++ from_rax true dst.

Lemma parity_trace {rt code} (a : addresses rt code) c lo l rc p fc x y left right dst u :
  let z := lane p in locate rc x = Some left -> locate rc y = Some right ->
  allowed rc c (lc_mem l) u z left -> allowed rc c (lc_mem l) u z right ->
  trace a c lo l (parity_lines rc p fc x y dst) u
    (delivered u (target_reg dst) (ieee_compare (format_of p) fc (read_input z left u) (read_input z right u))).
Proof.
  intros z X Y Left Right. unfold parity_lines.
  eapply trace_app; [exact (load_pair a c lo l rc p x y left right u X Y Left Right)|].
  intros v [Keep [I H]]. set (w := compare_lane (format_of p) (read_input z left u) (read_input z right u) v).
  eapply trace_app with (mid:=eq w).
  - eapply scalar_trace with (ops:=[CompareLane p XMM1 XMM0]); [destruct p; repeat constructor|].
    cbn [fold_left xmm_step]. now rewrite I,H.
  - intros v' <-. eapply trace_app; [apply trace_register; exact (parity_sequence a fc u w Keep)|].
    intros t [(B & M & Other) Byte]. unfold w in Byte. rewrite correct_predicate in Byte.
    eapply trace_app with (mid:=eq (set_reg S32 RAX (get_reg S8 RAX t) t)).
    + apply trace_register. split; [reflexivity|]. exists (fun _ s => set_reg S32 RAX (get_reg S8 RAX s) s).
      split; [apply ordinary_register with (i:=IMovzx S8 S32 RAX RAX); reflexivity|reflexivity].
    + intros r <-. apply deliver_rax; [apply predicate_range|]. split.
      * split; [exact B|]. split; [exact M|]. intros r Obs Ne. rewrite get_set_reg_other by exact Ne. now apply Other.
      * now rewrite regs_set_reg_32,Byte,predicate_range.
Qed.

Definition parity_ok rc d k op args := match k,op,args with
  | W,Cmp cc (Single|Double),[x;y] => match fcond_of cc,locate rc x,locate rc y with
    | Some _,Some _,Some _ => temp_is_w rc d && has_location rc d | _,_,_ => false end
  | _,_,_ => false end.
Definition fam_parity := let_family parity_ok.

Lemma parity_shape rc d k op args : parity_ok rc d k op args = true ->
  exists p fc x y s t, k = W /\ op = Cmp (predicate fc) (floating p) /\ args = [x;y] /\
    temp_is_w rc d = true /\ has_location rc d = true /\ locate rc x = Some s /\ locate rc y = Some t.
Proof.
  unfold parity_ok. destruct k; try discriminate. destruct op; try discriminate.
  destruct (fcond_of c) as [fc|] eqn:C; [|destruct k; destruct args as [|x [|y [|]]]; discriminate].
  assert (E : c = predicate fc) by (destruct c; try discriminate; injection C as <-; reflexivity).
  destruct k; try discriminate; destruct args as [|x [|y [|]]]; try discriminate;
    destruct (locate rc x) as [s|] eqn:X, (locate rc y) as [t|] eqn:Y; try discriminate;
    rewrite andb_true_iff; intros [Width Home]; [exists SingleLane|exists DoubleLane];
    exists fc,x,y,s,t; subst c; repeat split; assumption.
Qed.

Lemma parity_emit rc b idx d p fc x y : temp_is_w rc d = true -> let dst := nm_find d (rc_reg rc) in
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d W (Cmp (predicate fc) (floating p)) [x;y])))) =
    parity_lines rc p fc x y dst ++ write_back rc d dst.
Proof.
  intro Width. cbn zeta. unfold reinst_lines,rpinst_lines,rlet_lines,rstore_key,parity_lines,pair_load. rewrite Width.
  destruct (nm_find d _),p; cbv beta iota zeta delta [x87_op float_compute sse_class floating rfloat_op
    EmitOps.float_compare write_back from_rax]; rewrite <- !app_assoc; rewrite ?app_nil_r; reflexivity.
Qed.

Lemma parity_step ge f e locals b rest j m d p fc x y i h :
  value_x ge e (floating p) x = Some (WInt i) -> value_x ge e (floating p) y = Some (WInt h) ->
  inst_step ge (Semantics.mkFrame f e locals None (Exec b rest j)) m
    (Let d W (Cmp (predicate fc) (floating p)) [x;y]) =
    Some (IContinue (put d (WInt (ieee_compare (format_of p) fc i h)) e) locals m).
Proof. intros X Y. destruct p; cbn -[value_x Ops.op_res ieee_compare] in X,Y |- *; rewrite X,Y; destruct fc; reflexivity. Qed.

Theorem run_parity_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_parity.
Proof.
  intros V Plain Keep Built Typed. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built|exact Typed| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (parity_shape _ _ _ _ _ Ok) as (p & fc & x & y & s & t & -> & -> & -> & _).
    destruct p; reflexivity. }
  - intros item ord eb off idx d k op args Act Ok.
    destruct (parity_shape _ _ _ _ _ Ok) as (p & fc & x & y & s & t & -> & -> & -> & Width & _).
    split; [left; auto|]. apply no_resumes. unfold emitted. rewrite Act,parity_emit by exact Width.
    unfold parity_lines. rewrite !Forall_app. repeat split; try apply pair_form.
    + destruct p; repeat constructor.
    + destruct fc; repeat constructor.
    + repeat constructor.
    + destruct (nm_find d _); repeat constructor.
    + unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
  - intros c entry pl rc idx f st locals cs b locs rest j m fuel d k op args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (parity_shape _ _ _ _ _ Ok) as (p & fc & x & y & s & t & -> & -> & -> & Width & Loc & X & Y).
    assert (K : scalar_class (floating p)) by (right; destruct p; auto).
    specialize (Input [floating p;floating p]).
    destruct (scalar_operand rc x s ge pm st c entry m u _ K X) as [Left A].
    { intros n E. subst x. exact (Input n _ eq_refl (or_introl eq_refl) K). }
    destruct (scalar_operand rc y t ge pm st c entry m u _ K Y) as [Right B].
    { intros n E. subst y. exact (Input n _ eq_refl (or_intror (or_introl eq_refl)) K). }
    replace (integer_size (floating p)) with (lane p) in Left,Right,A,B by (destruct p; reflexivity).
    assert (Nonempty : parity_lines rc p fc x y (nm_find d (rc_reg rc)) <> [])
      by (intro E; apply app_eq_nil in E; discriminate (proj2 E)).
    cbn zeta. rewrite parity_emit by exact Width. split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|].
    refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d W (Cmp (predicate fc) (floating p)) [x;y] u
      (ieee_compare (format_of p) fc (read_input (lane p) s u) (read_input (lane p) t u)) _
      Skip Plan Context (or_introl (or_introl eq_refl)) Member Unique (Home Loc) _
      (parity_step ge f _ locals b (locs ++ rest) j m d p fc x y _ _ A B) Nonempty _).
    + apply predicate_range.
    + apply parity_trace; assumption.
Qed.

Theorem run_parity {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_parity.
Proof. exact (run_parity_by w md outputs a ge (FileRun a hs)). Qed.
End CallerMode.

Module ParityExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "unordered"() -> (RClass W) {
  @"entry": %"s" : Single = Div #0, #0;
            %"a" : W = (Cmp Ne Single) %"s", #0;
            %"d" : Double = (ExtF Single) %"s";
            %"b" : W = (Cmp Le Double) #0, %"d";
            %"u" : W = (Cmp Unord Double) %"d", %"d";
            %"t" : W = Xor %"a", %"b";
            %"r" : W = And %"t", %"u" => ret %"r"
} }].
End ParityExample.

Example unordered_selection : let md := ParityExample.program in
  Validate.valid md = Some true /\
  match force_pieces (module_code_allocated md) with Some _ => True | None => False end /\
  List.length (filter fam_parity (items md)) = 3%nat.
Proof. vm_compute. repeat split. Qed.
