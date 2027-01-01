(** A cursor operation occupies one IR instruction even when the ABI
    emits a call followed by a load. We recover that instruction and
    the source locations that surround it before matching the code. *)

From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Fuse Amd64Word Amd64Machine
  Amd64AuditCompiler Amd64Compiled Amd64Survives Located LocatedAllocation SelectDriver
  SelectLayout SelectWindows SelectLoadForm SelectLoad SelectSpill SelectAllocForm SelectExternal SelectALU SelectLet.
From Backend Require SelectInvoke.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition cursor_home x n := kept x n && temp x n P &&
  match locate (context x) (Tmp n), slot (rc_cx (context x)) (KLower (KTmp n)) with
  | Some _,Some _ => true | _,_ => false end.

Definition source_ok x n := SelectInvoke.no_local_objects (fn x) && cursor_home x n.

Definition cursor_op actions := match actions with
  | [ASnapshotCursor off d] => Some (Let d P VaArgs [Const off])
  | [AOrigin; AConsumeVa k (Tmp q) _ d] => Some (Let d k VaArg [Tmp q])
  | [AOrigin; AConsumeVa k (Const z) _ d] => Some (Let d k VaArg [Const z])
  | _ => None end.

Lemma plain xs i : fusion xs (FPlain i) -> xs = [i].
Proof.
  intro F. inversion F as [single pr src rest fi take Step]; subst.
  unfold fused_step in Step. match type of Step with
  | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] ptr]|] end.
  - destruct (_ && _) in Step; [|discriminate]. destruct (proven_access _ _ _ _) in Step; discriminate.
  - unfold fused_inst in Step. repeat match type of Step with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection Step as <- <-; reflexivity.
Qed.

Lemma selected xs idx actions i : cursor_op actions = Some i ->
  selected_chunk xs (EPlain idx (PAbi actions)) -> xs = [i].
Proof.
  intros Op C. inversion C as [ys j pi Plan|a b reads j p q e A B Flight]; subst.
  - destruct Plan as (fi & sy & payload & reads & F & L).
    apply plain. enough (fi = FPlain i) by congruence.
    unfold Abi.lower_inst in L. repeat match type of L with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection L as <-;
      try match type of Op with context [Abi.small_copy ?sy ?n ?r ?args] =>
        destruct (Abi.small_copy sy n r args) as [filter|]; [destruct filter|]; discriminate end;
      try match type of Op with context [AConsumeVa _ ?p _ _] => destruct p end;
      try discriminate; injection Op as <-; reflexivity.
  - unfold try_fuse_flight in Flight. repeat match type of Flight with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate.
Qed.

Lemma original g idx actions i : cursor_op actions = Some i -> interval g ->
  chosen g = [EPlain idx (PAbi actions)] -> exists lead trail,
    source g = lead ++ i :: trail /\ prepared_insts lead = [] /\ prepared_insts trail = [].
Proof.
  intros Op Pick One. unfold interval in Pick. rewrite One in Pick. inversion Pick as [|xs y rest ys C Tail Eq]; subst.
  inversion Tail; subst. rewrite app_nil_r,(selected _ _ _ _ Op C) in Eq.
  destruct (split_locations (source g)) as (lead & [|j trail] & E & Empty & Head);
    rewrite E in Eq; unfold prepared_insts in Eq,Empty; rewrite flat_map_app,Empty in Eq; [discriminate|].
  change ([i] = prepared_insts (j::trail)) in Eq.
  assert (Step : prepared_insts (j::trail) = prepared_check j :: prepared_insts trail) by (destruct j; try contradiction; reflexivity).
  rewrite Step in Eq. injection Eq as First Last. exists lead,trail. split; [|now split]. rewrite E.
  unfold cursor_op in Op. repeat match type of Op with (match ?v with _ => _ end) = _ => destruct v end;
    try discriminate; injection Op as <-; unfold prepared_check in First;
    repeat match type of First with _ = (match ?v with _ => _ end) => destruct v end;
    try discriminate; now rewrite <- First.
Qed.

(** Taking the address of the [[snapshot]] needs no helper call.
    A function with locals can reach this arm in the selection proof
    only once we admit variadic entries with locals. *)
Definition fam_snapshot x := match action x with
  | Instruction _ _ _ (EPlain _ (PAbi [ASnapshotCursor _ d])) =>
      cursor_home x va_snapshot && result_ok x d && forallb (uninterrupted runtime_name) (emitted x)
  | _ => false end.

Definition temp_consume x := match action x with
  | Instruction _ _ _ (EPlain _ (PAbi [AOrigin; AConsumeVa k (Tmp q) size d])) =>
      source_ok x q && SelectPollFrame.check (allocated_placement (fn x) (lowered x) (context x)) (context x) &&
      (match k with
       | P => (size =? 8) && result_ok x d
       | W | L | Double => (size =? (if class_eqb k W then 4 else 8)) && temp x d k && kept x d &&
           Bool.eqb (temp_is_w (context x) d) (class_eqb k W) && has_location (context x) d
       | _ => false end) && forallb (uninterrupted runtime_name) (emitted x)
  | _ => false end.

(** A literal has no [[capability]], so the helper stops before the
    caller needs a result home. Only the argument width matters. *)
Definition literal_size k n := match k with
  | Single | W => n =? 4
  | L | Double | P => n =? 8
  | Extended => n =? 16
  | _ => false end.

Definition literal_consume x := match action x with
  | Instruction _ _ _ (EPlain _ (PAbi [AOrigin; AConsumeVa k (Const _) n _])) => literal_size k n
  | _ => false end.

Definition fam_consume x := temp_consume x || literal_consume x.
