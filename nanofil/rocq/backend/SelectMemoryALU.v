(** The emitter can fold a spill reload into an arithmetic instruction.
    We check the operand order against the emitted lines before using
    the frame certificate for that read. The result can replace either
    operand without changing any retained [[capability]]. *)

From Stdlib Require Import List String Ascii Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AuditEffect Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located LocatedAllocation
  LocatedTyped Gimso SelectRep SelectFile SelectFragment SelectMoves SelectDriver SelectInv
  SelectLet SelectCompare SelectALU SelectSpill Fuse Amd64Compiled Amd64AuditCompiler.
From Backend Require RegsProof.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Inductive math := Plus | Calc (t : calculation).
Definition operator t := match t with Plus => Add | Calc q => operation q end.
Definition arguments t (x y : value) := match t with Calc Opposite => [x] | _ => [x;y] end.
Definition result_of t z x y := match t with Plus => wrap z (x+y) | Calc q => answer q z x y end.
Definition opcode_name t := match t with Plus => "add" | Calc q => mnemonic q end.
Definition memory_op t := match t with
  | Plus => MAdd | Calc Minus => MSub | Calc Mask => MAnd | Calc Union => MOr | Calc Toggle => MXor
  | Calc Product | Calc Opposite => MMul None end.
Definition arithmetic t z src dst := match t with
  | Plus => IBinary BAdd z src dst | Calc q => instruction_for q z src dst end.

Lemma result_range t z x y : wrap z x = x -> wrap z y = y -> wrap z (result_of t z x y) = result_of t z x y.
Proof. destruct t; [intros; apply wrap_wrap|apply answer_range]. Qed.

Definition math_op o := match o with
  | Add => Some Plus | Sub => Some (Calc Minus) | And => Some (Calc Mask) | Or => Some (Calc Union)
  | Xor => Some (Calc Toggle) | Mul => Some (Calc Product) | Neg => Some (Calc Opposite) | _ => None end.

(** The emitter has several shortcuts for the same operation. This
    check recognizes a load followed by one instruction, even if the
    load disappears because the value already occupies its destination. *)
Definition same_lines (xs ys : list line) : {xs = ys} + {xs <> ys}.
Proof. repeat first [apply string_dec | apply Z.eq_dec | apply ascii_dec | decide equality]. Defined.

Definition same_instr (x y : instr) : {x = y} + {x <> y}.
Proof. repeat first [apply Z.eq_dec | decide equality]. Defined.

Definition core rc half t x y dst := rint_op_into rc (operator t) (int_class half) (arguments t x y)
  dst (target_full dst) (target_low dst).
Definition ending t half (dst : option hreg) args := ins (opcode_name t) (class_suffix half) args.
Definition check_line rc half t x y dst args i :=
  let line := ending t half dst args in
  if same_lines (core rc half t x y dst)
    (rload_into rc x half (target_full dst) (target_low dst) ++ [line]) then
    match extra_decode line,audit_decode line with None,Some (Ordinary j) => if same_instr i j then true else false | _,_ => false end
  else false.

Definition check_rhs rc half t x y dst right :=
  let z := width half in let r := target_reg dst in
  let name := if half then target_low dst else target_full dst in
  let direct arg src := check_line rc half t x y dst
    (match t with Calc Opposite => [reg name] | _ => [arg;reg name] end) (arithmetic t z src r) in
  match right with
  | FromSlot off => check_line rc half t x y dst [Layout.mem (-off) "rbp";reg name]
      (IReadOp z (memory_op t) (mkAddress RBP (-off)) r)
  | FromReg q => negb (gpr_eqb (home_register q) r) && direct (reg (hreg_at q half)) (SReg (home_register q))
  | Literal n => match integer_immediate half n with
      | Some iv => direct (imm iv) (SImm iv) | None => false end
  end.

Definition accepts (check : rctx -> bool -> math -> value -> value -> option hreg -> input -> input -> bool)
  rc d half t x y := has_location rc d &&
  match locate rc x,locate rc y with
  | Some left_src,Some right_src => check rc half t x y (nm_find d (rc_reg rc)) left_src right_src
  | _,_ => false end.
Definition spill_ok check rc d k o args := match k,math_op o with
  | (W|L),Some t => let half := match k with W => true | _ => false end in
    match t,args with
    | Calc Opposite,[x] => accepts check rc d half t x (Const 0)
    | Calc Opposite,_ => false
    | _,[x;y] => accepts check rc d half t x y
    | _,_ => false end
  | _,_ => false end.
Definition direct rc half t x y dst (_ : input) := check_rhs rc half t x y dst.
Definition fam_spill := let_family (spill_ok direct).

Lemma check_sound rc half t x y dst args i : check_line rc half t x y dst args i = true ->
  core rc half t x y dst = rload_into rc x half (target_full dst) (target_low dst) ++ [ending t half dst args] /\
  (extra_decode (ending t half dst args) = None /\ audit_decode (ending t half dst args) = Some (Ordinary i)).
Proof.
  unfold check_line. destruct (same_lines _ _); [|discriminate].
  destruct (extra_decode _); [discriminate|].
  destruct (audit_decode _) as [op|]; [destruct op|]; try discriminate.
  destruct (same_instr _ _); [now subst|discriminate].
Qed.

Section Run.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Lemma last_step t half dst args i u post :
  (extra_decode (ending t half dst args) = None /\ audit_decode (ending t half dst args) = Some (Ordinary i)) ->
  (forall p n need, attempted (Basic (Ordinary i)) u = Some (p,n,need) -> FileCall.owned c (lc_mem l) u p n need) ->
  (forall h, exists v, Amd64Step.step h i u = Amd64Step.Next v /\ post v) ->
  trace a c lo l [ending t half dst args] u post.
Proof.
  intros [Extra Decode] Access Run. set (line := ending t half dst args) in *.
  assert (Call : local_call code line = None) by (destruct t as [|[]]; reflexivity).
  assert (Normal : helper_form line = line) by (destruct t as [|[]]; reflexivity).
  assert (Ret : is_ret line = false) by (destruct t as [|[]]; reflexivity).
  split.
  - exists (Basic (Ordinary i)). split.
    + unfold file_decode. now rewrite Call,Extra,Normal,Decode.
    + intros p n need Touch. rewrite file_attempted_basic in Touch. left. now apply Access.
  - intros h pc. destruct (Run h) as (v & Next & Done). exists v. split; [|exact Done].
    change (file_step a h pc line u = Some (Go (S pc),v)). unfold file_step. rewrite Call,Extra,Ret,Normal.
    rewrite (audit_decode_sound _ _ _ _ _ Decode). cbn [audit_step]. now rewrite Next.
Qed.

Lemma spill_trace rc half t x y dst left right u :
  locate rc x = Some left -> locate rc y = Some right -> (t = Calc Opposite -> y = Const 0) ->
  allowed rc c (lc_mem l) u (width half) left -> allowed rc c (lc_mem l) u (width half) right ->
  check_rhs rc half t x y dst right = true ->
  let z := width half in let r := target_reg dst in let p := read_input z left u in let q := read_input z right u in
  trace a c lo l (core rc half t x y dst) u (delivered u r (result_of t z p q)).
Proof.
  intros X Y Unary Left Right Ok z r p q.
  assert (Small : wrap z (result_of t z p q) = result_of t z p q) by (apply result_range; apply input_range).
  assert (Direct : forall args src, check_line rc half t x y dst args (arithmetic t z src r) = true ->
    (forall v, loaded z u r p v -> source_value z src v = q) ->
    trace a c lo l (core rc half t x y dst) u (delivered u r (result_of t z p q))).
  { intros args src Check Same. destruct (check_sound _ _ _ _ _ _ _ _ Check) as [E D]. rewrite E.
    eapply trace_app; [exact (load_first a c lo l rc x left half dst u X Left)|]. intros v Load.
    eapply last_step; [exact D|destruct t as [|[]],src; intros; discriminate|]. intro h.
    assert (Step : exists eff, Amd64Step.step h (arithmetic t z src r) v = Amd64Step.Next
      (set_flags h eff (set_reg z r (result_of t z (get_reg z r v) (source_value z src v)) v))).
    { destruct t as [|t']; [eexists; reflexivity|apply final_step]. }
    destruct Step as [eff Step]. fold z r p in Load. rewrite (Same v Load),(proj1 (proj2 Load)) in Step.
    eexists. split; [exact Step|]. pose proof (delivered_flags half r v u h eff (result_of t z p q) (proj1 Load)) as Done.
    fold z in Done. now rewrite Small in Done. }
  unfold check_rhs in Ok. destruct right as [reg|off|n].
  - apply andb_true_iff in Ok as [Ne Check]. eapply Direct; [exact Check|].
    intros v (_ & _ & Other). apply Other. intro E. unfold r in E. now rewrite E,gpr_eqb_refl in Ne.
  - destruct (check_sound _ _ _ _ _ _ _ _ Ok) as [E D]. rewrite E.
    eapply trace_app; [exact (load_first a c lo l rc x left half dst u X Left)|]. intros v [Keep [Value _]].
    destruct Keep as (Bytes & Map & Other).
    assert (BP : get_reg S64 RBP v = get_reg S64 RBP u).
    { apply Other; [now left|destruct dst as [s|]; [destruct s|]; discriminate]. }
    destruct Right as [entry Right]. destruct (slot_access_after rc c entry (lc_mem l) u v off z Read Right Bytes Map BP) as (_ & _ & Addr & Access & Own).
    eapply last_step; [exact D| |].
    + intros addr n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
      rewrite Addr in Touch. injection Touch as <- <- <-. exact Own.
    + intro h. cbn [Amd64Step.step]. fold z r. fold z r p in Value. rewrite Addr,Access,Bytes,BP,Value.
      set (pair := read_result (memory_op t) z p q).
      assert (Bits : wrap z (fst pair) = result_of t z p q).
      { assert (NotNeg : t <> Calc Opposite) by (intro N; rewrite (Unary N) in Y; discriminate).
        unfold pair. destruct t as [|[]]; try contradiction; try exact Small.
        cbn [memory_op read_result fst result_of answer]. rewrite product_bits,Z.mul_comm. reflexivity. }
      eexists. split; [reflexivity|]. pose proof (delivered_flags half r v u h (snd pair) (fst pair)
        (conj Bytes (conj Map Other))) as Done. fold z in Done. now rewrite Bits in Done.
  - destruct (integer_immediate half n) as [iv|] eqn:Imm; try discriminate.
    eapply Direct; [exact Ok|]. intros v _. pose proof (RegsProof.imm32_congruent _ _ _ Imm) as Same.
    destruct half; exact Same.
Qed.
End Run.

Lemma spill_shape check rc d k o args : spill_ok check rc d k o args = true ->
  exists half t x y lhs rhs, k = int_class half /\ o = operator t /\ args = arguments t x y /\
    (t = Calc Opposite -> y = Const 0) /\ has_location rc d = true /\ locate rc x = Some lhs /\
    locate rc y = Some rhs /\ check rc half t x y (nm_find d (rc_reg rc)) lhs rhs = true.
Proof.
  unfold spill_ok. destruct (math_op o) as [t|] eqn:Op; [|destruct k; discriminate].
  assert (o = operator t) as -> by (destruct o; inversion Op; reflexivity).
  intro Accepted. assert (Shape : exists half x y, k = int_class half /\ args = arguments t x y /\
    (t = Calc Opposite -> y = Const 0) /\ accepts check rc d half t x y = true).
  2: { destruct Shape as (half & x & y & -> & -> & Unary & Ok). unfold accepts in Ok.
       apply andb_true_iff in Ok as [Home Ok]. destruct (locate rc x) as [p|] eqn:X; try discriminate.
       destruct (locate rc y) as [q|] eqn:Y; try discriminate. exists half,t,x,y,p,q. auto 10. }
  destruct k; try discriminate; destruct t as [|[]]; destruct args as [|x [|y [|]]]; try discriminate;
    match goal with
    | |- exists _ _ _, W = _ /\ _ => exists true
    | |- exists _ _ _, L = _ /\ _ => exists false end;
    first [exists x,y | exists x,(Const 0)]; repeat split; try discriminate; exact Accepted.
Qed.

Lemma spill_lines rc b idx d half t x y :
  let dst := nm_find d (rc_reg rc) in
  reinst_lines rc b (EPlain idx (PInst (FPlain (Let d (int_class half) (operator t) (arguments t x y))))) =
    core rc half t x y dst ++ write_back rc d dst.
Proof.
  cbn zeta. unfold reinst_lines,rpinst_lines,rlet_lines,core.
  destruct (nm_find d _) as [r|]; [rewrite app_nil_r|]; destruct t as [|[]],half; reflexivity.
Qed.

Lemma spill_form code rc half t x y dst src : check_rhs rc half t x y dst src = true ->
  core rc half t x y dst <> [] /\ Forall (fun line => uninterrupted (outside_code code) line = true) (core rc half t x y dst).
Proof.
  unfold check_rhs. destruct src as [q|off|n]; intro Ok.
  1: apply andb_true_iff in Ok as [_ Ok].
  3: destruct (integer_immediate half n); [|discriminate].
  all: destruct (check_sound _ _ _ _ _ _ _ _ Ok) as [E _]; rewrite E;
    split; [intro Empty; apply app_eq_nil in Empty; discriminate (proj2 Empty)|];
    apply Forall_app; split; [|constructor; [destruct t as [|[]]; reflexivity|constructor]].
  all: unfold rload_into,load_const_reg,with_slot; destruct x; repeat match goal with
    | |- context [if ?b then _ else _] => destruct b
    | |- context [match nm_find ?n ?m with _ => _ end] => destruct (nm_find n m)
    | |- context [match slot ?cx ?key with _ => _ end] => destruct (slot cx key)
    end; repeat constructor.
Qed.

Lemma run_arithmetic_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) check :
  (forall rc half t x y dst p q, check rc half t x y dst p q = true ->
    core rc half t x y dst <> [] /\ Forall (fun line => uninterrupted (outside_code (output_lines outputs)) line = true) (core rc half t x y dst)) ->
  (forall c lo l rc half t x y dst p q u, locate rc x = Some p -> locate rc y = Some q ->
    (t = Calc Opposite -> y = Const 0) -> allowed rc c (lc_mem l) u (width half) p ->
    allowed rc c (lc_mem l) u (width half) q -> check rc half t x y dst p q = true ->
    trace a c lo l (core rc half t x y dst) u (delivered u (target_reg dst)
      (result_of t (width half) (read_input (width half) p u) (read_input (width half) q u)))) ->
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) (let_family (spill_ok check)).
Proof.
  intros Form Run V Plain Keep Built Typed. apply (run_let_homes_by w md outputs a ge route _); [|exact V|exact Plain|exact Keep|exact Built|exact Typed| |].
  { apply let_stays. intros rc d k op args Ok.
    destruct (spill_shape check _ _ _ _ _ Ok) as (half & t & x & y & p & q & -> & -> & -> & _).
    destruct half,t as [|[]]; reflexivity. }
  - intros item ord eb off idx d k o args Act Ok.
    destruct (spill_shape check _ _ _ _ _ Ok) as (half & t & x & y & p & q & -> & -> & -> & _ & _ & _ & _ & Check).
    split; [left; destruct half; auto|]. apply no_resumes. unfold emitted. rewrite Act,spill_lines. apply Forall_app. split.
    + exact (proj2 (Form _ _ _ _ _ _ _ _ Check)).
    + unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor.
  - intros c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u sy lo pm Skip Ok Plan Context Member Unique Home Input.
    destruct (spill_shape check _ _ _ _ _ Ok) as (half & t & x & y & p & q & -> & -> & -> & Unary & Loc & X & Y & Check).
    assert (K : int_class half = W \/ int_class half = L) by (destruct half; auto).
    destruct (operand_value rc x p ge pm st c entry m u half X) as [Left A].
    { intros n ->. destruct t as [|[]],half; (eapply Input; [reflexivity|now left|now left]). }
    destruct (operand_value rc y q ge pm st c entry m u half Y) as [Right B].
    { intros n ->. destruct t as [|[]],half; try (specialize (Unary eq_refl); discriminate);
        (eapply Input; [reflexivity|right; now left|now left]). }
    pose proof (proj1 (Form _ _ _ _ _ _ _ _ Check)) as Nonempty.
    cbn zeta. rewrite spill_lines. split; [intro E; apply app_eq_nil in E; exact (Nonempty (proj1 E))|].
    refine (finish_trace md c entry a ge pl rc f st locals cs b locs rest j m fuel d (int_class half) _ _ u _ _
      Skip Plan Context (or_introl K) Member Unique (Home Loc) _ _ Nonempty
      (Run c lo (cursor f st locals cs b (Let d (int_class half) (operator t) (arguments t x y)::locs ++ rest) j m fuel)
        rc half t x y _ p q u X Y Unary Left Right Check)).
    + replace (integer_size (int_class half)) with (width half) by (destruct half; reflexivity).
      apply result_range; apply input_range.
    + unfold pm,lo in *. destruct t as [|[]],half;
        cbn -[value_x view lo_place read_input] in A,B |- *; rewrite A,?B; reflexivity.
Qed.

Theorem run_spill_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge (route : routing a) :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving_by w md outputs a ge allow_locals route (result:=result) fam_spill.
Proof.
  apply (run_arithmetic_by w md outputs a ge route direct (fun rc half t x y dst _ q =>
    spill_form _ rc half t x y dst q) (spill_trace a)).
Qed.

Theorem run_spill {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md outputs {rt} (a : addresses rt (output_lines outputs)) ge hs :
  validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands (layout_of md) l) ->
  linked_preserving w md outputs a ge allow_locals hs (result:=result) fam_spill.
Proof. exact (run_spill_by w md outputs a ge (FileRun a hs)). Qed.
End CallerMode.

Module SpillExample.
Import IRNotation.
Definition program := [IFunc ir_fn{ "export" "spill"(L %"a", L %"b", L %"c", L %"d", L %"e",
  L %"f", L %"g", L %"h", L %"i") -> (RClass W) {
  @"entry": %"r" : W = Neg %"g";
            %"x" : L = Neg %"i";
            %"y" : L = Sub %"a", %"h";
            %"z" : L = Xor %"x", %"y";
            %"u" : L = And %"z", %"b";
            %"v" : L = Or %"u", %"c";
            %"w" : L = Mul %"v", %"d";
            %"j" : L = Add %"w", %"e";
            %"k" : L = Sub %"j", %"f";
            %"l" : L = Sub %"k", %"g";
            %"m" : W = Mul %"l", %"r" => ret %"m"
} }].
End SpillExample.

Example selected_spills : Validate.valid SpillExample.program = Some true /\
  match force_pieces (module_code_allocated SpillExample.program) with Some _ => True | None => False end /\
  List.length (filter fam_spill (items SpillExample.program)) = 10%nat.
Proof. vm_compute. repeat split. Qed.
