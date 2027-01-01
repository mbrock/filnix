(** A [[flight]] computes an address with the same instructions as a
    long integer operation. We check the address instructions separately
    because the emitter can copy the [[lower]] before or after them. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect Amd64AllocatedHome
  Amd64StaticUsesLines Amd64File Located LocatedAllocation Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectDriver SelectInv SelectLet SelectCompare SelectALU SelectSpill
  SelectScratch SelectMemoryALU SelectThree SelectStaged SelectArith Fuse Amd64Compiled Amd64AuditCompiler.
From Backend Require RegsProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive adjustment := Increase | Decrease | Unchanged.
Definition adjust_op t := match t with Increase => Add | Decrease => Sub | Unchanged => Copy end.
Definition adjust_math t := match t with Decrease => Calc Minus | _ => Plus end.
Definition adjust_args t (x y : flight_arg) := match t with Unchanged => [x] | _ => [x;y] end.
Definition adjust_result t x y := match t with
  | Increase => wrap S64 (x+y) | Decrease => wrap S64 (x-y) | Unchanged => x end.
Definition adjust_lines rc t x y dst := rflight_addr_into rc (adjust_op t)
  (adjust_args t x y) dst (target_full dst).

(** Addition can stage a wide literal in RCX after loading the other
    operand. We can check the operands in reverse order only if the
    emitter produces exactly the same instructions in both orders.
    When both inputs occupy the destination, the processor reads the
    old register twice before it writes the sum. *)
Definition offset_ok rc t x y dst p q :=
  let op := adjust_math t in
  let a := flight_arg_val x in let b := flight_arg_val y in
  match t with
  | Unchanged => true
  | _ => check_rhs rc false op a b dst q || three rc false op a b dst p q ||
    staged rc false op a b dst p q ||
    match q with
    | Literal n => (wrap S64 n =? 0) &&
      (if same_lines (core rc false op a b dst) (rload_into rc a false (target_full dst) (target_low dst))
       then true else false)
    | _ => false end ||
    match t,p with
    | Increase,Literal n =>
      (if same_lines (core rc false op a b dst) (core rc false op b a dst)
       then staged rc false op b a dst q p else false) ||
      (wrap S64 n =? 0) &&
      (if same_lines (core rc false op a b dst) (rload_into rc b false (target_full dst) (target_low dst))
       then true else false)
    | Increase,FromReg r => match q,dst with
      | FromReg s,Some d => hreg_eqb r d && hreg_eqb s d &&
          (if same_lines (core rc false op a b dst) [ins "add" "q" [reg (hreg64 d);reg (hreg64 d)]]
           then true else false)
      | _,_ => false end
    | _,_ => false end
  end.

Section Lines.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Lemma move_address rc x p dst u : locate rc x = Some p -> allowed rc c (lc_mem l) u S64 p ->
  trace a c lo l (rload_into rc x false (target_full dst) (target_low dst)) u
    (delivered u (target_reg dst) (read_input S64 p u)).
Proof.
  intros X Left. rewrite <- (app_nil_r (rload_into rc x false (target_full dst) (target_low dst))).
  eapply trace_app; [exact (load_first a c lo l rc x p false dst u X Left)|].
  intros v [Keep [Value _]]. now split.
Qed.

Lemma offset_trace rc t x y dst p q u :
  locate rc (flight_arg_val x) = Some p -> locate rc (flight_arg_val y) = Some q ->
  allowed rc c (lc_mem l) u S64 p -> allowed rc c (lc_mem l) u S64 q -> offset_ok rc t x y dst p q = true ->
  trace a c lo l (adjust_lines rc t x y dst) u
    (delivered u (target_reg dst) (adjust_result t (read_input S64 p u) (read_input S64 q u))).
Proof.
  intros X Y Left Right Check. destruct t; [| |destruct dst; now apply move_address].
  all: match goal with |- context [adjust_lines _ ?k _ _ _] =>
    replace (adjust_lines rc k x y dst) with (core rc false (adjust_math k) (flight_arg_val x) (flight_arg_val y) dst)
      by (destruct dst; reflexivity);
    change (trace a c lo l (core rc false (adjust_math k) (flight_arg_val x) (flight_arg_val y) dst) u
      (delivered u (target_reg dst) (result_of (adjust_math k) S64 (read_input S64 p u) (read_input S64 q u)))) end.
  all: cbn [offset_ok adjust_math] in Check |- *; rewrite !orb_true_iff in Check;
    destruct Check as [[[[Direct|Three]|Stage]|Zero]|LeftZero].
  all: try solve [discriminate LeftZero].
  5: { destruct p as [r| |n]; try discriminate.
       { destruct q as [s| |],dst as [d|]; try discriminate.
         apply andb_true_iff in LeftZero as [Regs Lines]. apply andb_true_iff in Regs as [R S].
         apply RegsProof.hreg_eqb_spec in R,S. subst r s.
         destruct (same_lines _ _) as [Eq|]; [|discriminate]. rewrite Eq.
         exact (sum_trace a c lo l _ _ _ _ _ u
           (inplace a false d (reg (hreg64 d)) (SReg (home_register d)) ltac:(destruct d; reflexivity))). }
       apply orb_true_iff in LeftZero as [Swap|Zero].
       - destruct (same_lines _ _) as [Eq|]; [|discriminate]. rewrite Eq.
         cbn [result_of]. rewrite Z.add_comm.
         exact (staged_trace a c lo l rc false Plus _ _ dst q (Literal n) u Y X Right Left Swap).
       - apply andb_true_iff in Zero as [Z E]. apply Z.eqb_eq in Z.
         destruct (same_lines _ _) as [Eq|]; try discriminate.
         rewrite Eq; cbn [result_of answer read_input]; rewrite Z, Z.add_0_l,input_range; now apply move_address. }
  all: try solve [eapply spill_trace; [exact X|exact Y|intros; discriminate|exact Left|exact Right|exact Direct]].
  all: try solve [destruct (matching_line _ _ _ _ _ _ _ _ Three) as (line & E & ->);
    destruct p as [r|off|n],q as [s|off'|m]; cbn [triple] in E; try discriminate;
    repeat match type of E with context [integer_immediate ?h ?i] =>
      destruct (integer_immediate h i) as [iv|] eqn:Imm; try discriminate end;
    injection E as <-; cbn [result_of answer read_input];
    first [exact (sum_trace a c lo l _ _ _ _ _ u (index_line a false dst r s))|
      exact (displacement a c lo l false dst r _ _ u Imm)|
      rewrite Z.add_comm; exact (displacement a c lo l false dst s _ _ u Imm)|
      pose proof (displacement a c lo l false dst r _ _ u Imm) as Run;
      cbn zeta in Run; rewrite wrap_add_r in Run; rewrite wrap_sub_r; exact Run]].
  all: try solve [destruct q; try discriminate; apply andb_true_iff in Zero as [Z E];
    apply Z.eqb_eq in Z; destruct (same_lines _ _) as [Eq|]; try discriminate;
    rewrite Eq; cbn [result_of answer read_input]; rewrite Z,?Z.add_0_r,?Z.sub_0_r,input_range; now apply move_address].
  all: eapply staged_trace; [exact X|exact Y|exact Left|exact Right|exact Stage].
Qed.
End Lines.
