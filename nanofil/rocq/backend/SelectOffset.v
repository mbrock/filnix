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
    | Increase,Literal n => (wrap S64 n =? 0) &&
      (if same_lines (core rc false op a b dst) (rload_into rc b false (target_full dst) (target_low dst))
       then true else false)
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
  all: try solve [destruct p; try discriminate; apply andb_true_iff in LeftZero as [Z E];
    apply Z.eqb_eq in Z; destruct (same_lines _ _) as [Eq|]; try discriminate;
    rewrite Eq; cbn [result_of answer read_input]; rewrite Z, Z.add_0_l,input_range; now apply move_address].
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
  all: destruct (staged_cases _ _ _ _ _ _ _ _ Stage) as [(Comm & Swap & ->)|(Binary & early & When & ->)];
    try discriminate.
  1: { cbn [result_of]. rewrite Z.add_comm.
       exact (spill_trace a c lo l rc false Plus _ _ dst q p u Y X ltac:(discriminate) Right Left Swap). }
  all: assert (Ne : target_reg dst <> RCX) by (destruct dst as [r|]; [destruct r|]; discriminate).
  all: assert (Scratch : forall v i r, observed r -> get_reg S64 r (set_reg S64 RCX i v) = get_reg S64 r v)
    by (intros v i r Obs; apply get_set_reg_other; destruct Obs as [->|[->|[g ->]]]; try discriminate; destruct g; discriminate).
  all: unfold via_count; destruct early; rewrite <- app_assoc.
  all: try solve [pose proof (stage_operand a c lo l rc _ q false "c" RCX u Y Right (or_intror (conj eq_refl eq_refl))) as Save;
    eapply trace_app with (mid:=eq (set_reg S64 RCX (read_input S64 q u) u));
      [eapply trace_move; [exact Save|reflexivity]|]; intros v <-;
    destruct (after_stage rc c (lc_mem l) u S64 p RCX (read_input S64 q u) (or_intror eq_refl) Left) as [Access Same];
    eapply trace_app; [exact (load_first a c lo l rc _ p false dst _ X Access)|];
    intros v [(B & M & O) [Value Other]]; apply count_finish; try apply input_range;
    [exact Binary|split; [exact B|]; split; [exact M|]; intros r Obs Diff; rewrite O by assumption; now apply Scratch
    |rewrite Value; exact Same|rewrite Other by congruence; now rewrite get_set_reg_same,input_range by (cbn; lia)]].
  all: destruct When as [Bad|[n ->]]; [discriminate|];
    eapply trace_app; [exact (load_first a c lo l rc _ p false dst u X Left)|]; intros v [(B & M & O) [Value _]];
    eapply trace_app with (mid:=eq (set_reg S64 RCX (read_input S64 (Literal n) v) v));
      [eapply trace_move; [exact (stage_operand a c lo l rc _ (Literal n) false "c" RCX v Y I
      (or_intror (conj eq_refl eq_refl)))|reflexivity]|]; intros mid <-;
    apply count_finish; try apply input_range;
    [exact Binary|split; [exact B|]; split; [exact M|]; intros r Obs Diff; rewrite Scratch by assumption; now apply O
    |now rewrite get_set_reg_other by assumption|now rewrite get_set_reg_same,input_range by (cbn; lia)].
Qed.
End Lines.
