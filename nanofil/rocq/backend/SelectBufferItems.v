(** A pointer occupies two words in a result buffer. Counting the words
    alone would let one pointer take the other pointer's [[lower]].
    The packet decoder pairs each address with its own lower before we
    check the operand homes. This test classifies the return instruction.
    It does not establish that the caller lent the storage or can resume. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Validate Dominance.
From Backend Require Import Plan Abi Regs Amd64StaticUsesLines Amd64Survives Amd64EmitAllocation
  SelectDriver SelectFamilies.
From Backend Require LocatedBranch SelectObligations SelectPacket SelectJumpInput
  ResultRow SelectBufferInputs.
Import ListNotations.
Local Open Scope Z_scope.

Definition row x ws :=
  match fn_ret (fn x), pl_return (lowered x), SelectPacket.unpack ws with
  | RTuple [P;P], Buffer 4, Some [Arg P a; Arg P b] => pointer_source x a && pointer_source x b
  | RTuple [P;L], Buffer 3, Some [Arg P a; Arg L b] => pointer_source x a && integer_source x L b
  | RTuple [L;P], Buffer 3, Some [Arg L a; Arg P b] => integer_source x L a && pointer_source x b
  | _, _, _ => false end.

Definition accepts x := match action x with
  | Terminator _ eb => match eb_jump eb with
    | EJumpPlain (PReturnBuffer ws) => row x ws
    | _ => false end
  | _ => false end.

Lemma same v : value_eqb v v = true.
Proof. destruct v; cbn; [apply name_eqb_true|apply Z.eqb_eq|apply name_eqb_true]; reflexivity. Qed.

(** Allocation can fuse a comparison with a branch. A plain buffer
    return still has exactly the words of its original plan block. *)
Lemma allocated md sy x eb ws : valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function sy (fn x) = Some (lowered x) ->
  allocated_context sy (fn x) (lowered x) = Some (context x) ->
  In eb (allocated_blocks (lowered x)) -> eb_jump eb = EJumpPlain (PReturnBuffer ws) ->
  row x ws = true.
Proof.
  intros V M Low C B J. rewrite allocated_blocks_map in B.
  apply in_map_iff in B as (pb & <- & Here).
  pose proof (LocatedBranch.branch_choice (plan_read_counts_acc (pl_blocks (lowered x)) nm_empty) pb) as Form.
  rewrite J in Form. assert (Jump : pb_jump pb = PReturnBuffer ws) by (inversion Form; reflexivity).
  destruct (SelectBufferInputs.row md sy x pb ws V M Low C Here Jump)
    as (k & h & n & a & b & Ret & Large & Proto & -> & A & D).
  unfold row. rewrite Ret,Proto.
  destruct Large as [H|[H|[H|[]]]]; injection H as <- <- <-;
    cbn [ResultRow.result_words combine map fst snd fast_args flat_map app SelectPacket.unpack option_map];
    rewrite !same; apply andb_true_iff; split; assumption.
Qed.

(** Validation suffices for every buffered terminator in the driver's
    list. The proof needs neither an entry policy nor an encoded file. *)
Theorem enumerated md x n eb ws : valid md = Some true -> In x (items md) ->
  action x = Terminator n eb -> eb_jump eb = EJumpPlain (PReturnBuffer ws) -> accepts x = true.
Proof.
  intros V Here Act J. unfold accepts. rewrite Act,J.
  apply item_origin in Here as (i & f & pl & rc & At & _ & Low & C & I).
  apply SelectObligations.actions in I as (a & -> & Req). cbn [action] in Act. subst a.
  destruct Req as [E|[[_ E]|(m & b & B & [[_ E]|[(off & op & Op & E)|E]])]]; try discriminate.
  injection E as -> ->. eapply allocated; [exact V|exact (nth_error_In _ _ At)|exact Low|exact C|exact (nth_error_In _ _ B)|exact J].
Qed.
