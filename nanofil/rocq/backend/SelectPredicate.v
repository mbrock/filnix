(** A comparison produces zero or one. The processor writes one byte
    first, then clears the remaining bits of the register. The same
    sequence works for both word and long results. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome Amd64StaticUsesLines
  Amd64File Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectFragment SelectMoves
  SelectDriver SelectInv SelectLet SelectCompare SelectALU SelectSpill SelectScratch SelectFlags
  Fuse Amd64Compiled Amd64AuditCompiler.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition bit_lines suffix dst := [ins0 ("set" ++ suffix)%string [reg "al"];
  ins "movzb" "l" [reg "al"; reg (target_low dst)]].

Lemma bit_sequence {rt code} (a : addresses rt code) cc suffix dst u v :
  cond_code cc = Some suffix -> unchanged u v RAX ->
  sequence a (bit_lines suffix dst) v (delivered u (target_reg dst) (flag_bit cc v)).
Proof.
  intros Code (Bytes & Map & Other).
  assert (SetLine : register_line a (ins0 ("set" ++ suffix)%string [reg "al"])
    (fun _ w => set_reg S8 RAX (flag_bit cc w) w)).
  { apply ordinary_register with (i:=ISet (test_for cc) RAX); try reflexivity;
      destruct cc; try discriminate; injection Code as <-; reflexivity. }
  assert (Move : register_line a (ins "movzb" "l" [reg "al"; reg (target_low dst)])
    (fun _ w => set_reg S32 (target_reg dst) (get_reg S8 RAX w) w)).
  { apply ordinary_register with (i:=IMovzx S8 S32 RAX (target_reg dst)); try reflexivity.
    destruct dst as [[]|]; reflexivity. }
  split; [destruct cc; try discriminate; injection Code as <-; reflexivity|].
  eexists. split; [exact SetLine|]. intro h. split; [reflexivity|]. eexists. split; [exact Move|]. intro h'.
  split.
  - split; [exact Bytes|]. split; [exact Map|]. intros r Obs Ne. rewrite get_set_reg_other by exact Ne.
    assert (NotA : r <> RAX) by (destruct Obs as [->|[->|[q ->]]]; [discriminate|discriminate|destruct q; discriminate]).
    rewrite get_set_reg_other by exact NotA. now apply Other.
  - rewrite (get_set_reg_same S8 S8) by easy. unfold flag_bit. destruct (condition_holds _ _); unfold get_reg,set_reg; cbn [regs].
    all: rewrite gpr_eqb_refl; reflexivity.
Qed.

Definition predicate_ok rc d k o args := match k,o,args with
  | (W|L),Cmp cc (W|L),[x;y] => match cond_code cc,locate rc x,locate rc y with
    | Some _,Some _,Some _ => has_location rc d && negb (compare_ok rc d k o args)
    | _,_,_ => false end
  | _,_,_ => false end.
Definition fam_predicate := let_family predicate_ok.

Lemma predicate_shape rc d k o args : predicate_ok rc d k o args = true ->
  exists out half cc suffix x y p q, k = int_class out /\ o = Cmp cc (int_class half) /\ args = [x;y] /\
    cond_code cc = Some suffix /\ locate rc x = Some p /\ locate rc y = Some q /\ has_location rc d = true.
Proof.
  destruct k; try discriminate; destruct o; try discriminate;
  match goal with |- context [Cmp ?c ?k] => rename c into cc; destruct k end; try discriminate;
    destruct args as [|x [|y [|]]]; try discriminate; unfold predicate_ok;
    destruct (cond_code cc) as [suffix|] eqn:Code; try discriminate;
    destruct (locate rc x) as [p|] eqn:X; try discriminate; destruct (locate rc y) as [q|] eqn:Y; try discriminate;
    rewrite andb_true_iff; intros [Home _].
  - exists true,true,cc,suffix,x,y,p,q. now repeat split.
  - exists true,false,cc,suffix,x,y,p,q. now repeat split.
  - exists false,true,cc,suffix,x,y,p,q. now repeat split.
  - exists false,false,cc,suffix,x,y,p,q. now repeat split.
Qed.

Lemma predicate_code rc b idx d out half cc suffix x y : let dst := nm_find d (rc_reg rc) in
  cond_code cc = Some suffix ->
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (int_class out) (Cmp cc (int_class half)) [x;y])))) =
  (rcompare_flags rc (int_class half) x y ++ bit_lines suffix dst) ++ write_back rc d dst.
Proof.
  cbn zeta. intro Code. unfold reinst_lines,rpinst_lines,rlet_lines.
  destruct (nm_find d _); [rewrite app_nil_r|]; destruct out,half;
    cbn [int_class x87_op float_compute sse_class rint_op_into class_half]; now rewrite Code.
Qed.

Lemma predicate_form code rc half x y :
  Forall (fun line => uninterrupted (outside_code code) line = true) (rcompare_flags rc (int_class half) x y).
Proof.
  assert (Right : forall r, Forall (fun line => uninterrupted (outside_code code) line = true) (rcompare_with_reg rc half r y)).
  { intro r. unfold rcompare_with_reg. destruct (direct_src_operand _ _ _); [repeat constructor|].
    apply Forall_app. split; [apply (stage_form _ _ _ half)|repeat constructor]. }
  pose proof (stage_form code rc x half "a") as Left.
  destruct half,x; cbn [int_class rcompare_flags] in *; try destruct (nm_find _ _);
    try apply Right; apply Forall_app; split; auto.
Qed.

Theorem run_predicate_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md os a ge allow_locals route (result:=result) fam_predicate.
Proof.
  intros V Plain Keep Built Typed. apply (run_let_homes_by w md os a ge route _); [|exact V|exact Plain|exact Keep|exact Built|exact Typed| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (predicate_shape _ _ _ _ _ Ok) as (out & half & cc & suffix & x & y & p & q & -> & -> & -> & _).
    destruct out,half; reflexivity. }
  - intros item ord eb off idx d k o args Act Ok.
    destruct (predicate_shape _ _ _ _ _ Ok) as (out & half & cc & suffix & x & y & p & q & -> & -> & -> & Code & _).
    split; [left; destruct out; auto|]. apply no_resumes. unfold emitted. rewrite Act,(predicate_code _ _ _ _ _ _ _ _ _ _ Code).
    rewrite !Forall_app. split.
    + split; [apply predicate_form|destruct cc; try discriminate; injection Code as <-; repeat constructor].
    + unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
  - intros c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Ctx Member Unique Home Input.
    destruct (predicate_shape _ _ _ _ _ Ok) as (out & half & cc & suffix & x & y & p & q & -> & -> & -> & Code & X & Y & Dest).
    pose (k := int_class half). set (z := width half).
    assert (K : scalar_class k) by (left; unfold k; destruct half; auto).
    assert (Classes : op_arg_classes (Cmp cc k) (int_class out) = Some [k;k]) by reflexivity.
    destruct (operand_value rc x p ge pm st c entry m u half X) as [Left A].
    { intros n E. subst x. exact (Input _ n k Classes (or_introl eq_refl) K). }
    destruct (operand_value rc y q ge pm st c entry m u half Y) as [Right B].
    { intros n E. subst y. exact (Input _ n k Classes (or_intror (or_introl eq_refl)) K). }
    pose proof (compare_bit half cc suffix (read_input z p u) (read_input z q u) (fun _ => false) u Code
      ltac:(rewrite <- (input_range z p u); apply wrap_range) ltac:(rewrite <- (input_range z q u); apply wrap_range)) as Bit.
    cbn zeta in Bit.
    match type of Bit with context [if ?test then _ else _] => set (bit := if test then 1 else 0) in Bit end.
    cbn zeta. rewrite (predicate_code _ _ _ _ _ _ _ _ _ _ Code).
    assert (NE : rcompare_flags rc k x y ++ bit_lines suffix (nm_find d (rc_reg rc)) <> []).
    { intro Empty. apply app_eq_nil in Empty as [_ Bad]. discriminate. }
    split; [intro E; apply app_eq_nil in E; exact (NE (proj1 E))|].
    assert (Width : int_class out = W \/ int_class out = L) by (destruct out; auto).
    refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d (int_class out) _ _ u bit _
      Skip Plan Ctx (or_introl Width) Member Unique (Home Dest) _ _ NE _).
    + unfold bit. destruct out,(condition_holds _ _); reflexivity.
    + unfold pm,lo in A,B. unfold z in Bit. destruct out,half;
        cbn -[value_x view lo_place read_input cond_bit] in A,B,Bit |- *; rewrite A,B;
        cbn -[cond_bit read_input]; rewrite Bit; reflexivity.
    + eapply trace_app; [eapply flags_trace; [exact Code|exact X|exact Y|exact Left|exact Right]|].
      intros v [Same Value]. unfold z in Bit. rewrite Bit in Value. injection Value as ->. apply trace_register.
      exact (bit_sequence a cc suffix _ u v Code Same).
Qed.

Theorem run_predicate {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md os a ge allow_locals hs (result:=result) fam_predicate.
Proof. exact (run_predicate_by w md os a ge (FileRun a hs)). Qed.

Import IRNotation.

(** The first comparison reads its right operand from the stack and
    spills the result. The second needs a constant too large for the
    immediate field of the instruction. *)
Definition predicate_example := [IFunc ir_fn{ "export" "compare"() -> (RClass W) {
  @"start": %"a" : W = Copy #1; %"b" : W = Copy #2; %"c" : W = Copy #3;
    %"d" : W = Copy #4; %"e" : W = Copy #5; %"f" : W = Copy #6;
    %"g" : W = Copy #7; %"h" : L = Copy #4294967295; %"i" : W = Copy #129;
    %"x" : W = (Cmp Slt W) %"h", %"i"; %"y" : W = (Cmp Ult L) %"h", #4294967297;
    %"j" : W = Add %"a", %"b"; %"k" : W = Add %"j", %"c";
    %"l" : W = Add %"k", %"d"; %"m" : W = Add %"l", %"e";
    %"n" : W = Add %"m", %"f"; %"o" : W = Add %"n", %"g";
    %"p" : W = Add %"o", %"x"; %"r" : W = Add %"p", %"y" => ret %"r"
} }].

Example selected_predicate : validated predicate_example /\
  match force_pieces (module_code_allocated predicate_example) with
  | Some _ => List.length (filter fam_predicate (items predicate_example)) = 2%nat
  | None => False end.
Proof. vm_compute. now split. Qed.
End CallerMode.
