(** The register holding a function pointer may have held other values
    earlier in the block. We identify the pointer by replaying the
    single definition of the name that the function check reads. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Ops Semantics Validate Runtime
  Machine Dominance Sites Evidence Walk Steps Identity Invariant Single Chain Renew.
From Backend Require Import Located LocatedAllocation LocatedNeed Gimso SelectRep SelectDriver
  SelectTyped SelectLiveness LocatedReplay LocatedReuse.
From Backend Require SelectRuntime LocatedLive.
Import ListNotations.

Definition copied_function f p :=
  match lookup p (single_definitions f) with
  | Some (DInst (Let d P Copy [Global n])) => if name_eqb d p then Some n else None
  | _ => None end.

Lemma copied_function_spec f p n : copied_function f p = Some n ->
  lookup p (single_definitions f) = Some (DInst (Let p P Copy [Global n])).
Proof.
  unfold copied_function. destruct (lookup p _) as [[| |[d k o xs| | | | | | | | | | ]]|]; try discriminate.
  destruct k; try discriminate. destruct o; try discriminate.
  destruct xs as [|[| |s] [|v rest]]; try discriminate.
  destruct (name_eqb d p) eqn:E; [|discriminate]. apply name_eqb_true in E. subst d. now intros [= ->].
Qed.

Theorem checked_copy w md ge c l b q p rest j n base :
  let fr := frame_of (layout_of md) (lc_frame l) in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> replay md ge c l -> fr_doomed fr = None ->
  fr_at fr = Exec b (Let q F CheckFunction [Tmp p]::rest) j ->
  copied_function (fr_fn fr) p = Some n -> lookup n (ge_globals ge) = Some (mkPtr base (Fn n)) ->
  lookup p (fr_env fr) = Some (WPtr (mkPtr base (Fn n))).
Proof.
  intros fr V Plain Reads Env Ready Run (_ & _ & Witness) Good At CopyOk GlobalOk.
  destruct (reached_ready _ _ _ _ _ V Plain Reads Env Ready Run) as [InFile [Names0 Site]].
  set (i := Let q F CheckFunction [Tmp p]) in *.
  assert (Valid : checked_module md).
  { split; [exact V|]. change (lf_at (lc_frame l) = Exec b (i::rest) j) in At. rewrite At in Site.
    inversion Site as [| |blk k ins Found Reach Suffix Bound Scope]; subst.
    apply existsb_exists. exists (IFunc (lf_fn (lc_frame l))). split; [exact InFile|].
    apply existsb_exists. exists blk. split; [exact (proj1 (find_block_in _ _ _ Found))|].
    apply orb_true_iff. left. apply existsb_exists. exists i. split; [|reflexivity].
    destruct (skipn_cons _ _ _ _ _ Suffix) as (N & _). now apply nth_error_In in N. }
  destruct (Witness Valid) as (state & fuel & init & first & _ & _ & Link & [[_ [Bad|Scope]] _] & _);
    subst fr; destruct Link as [f e st ls why pt cs ds m fuel' D Member Stack Here Names Agree]; [contradiction|].
  set (ir := mkFrame f e ls why pt). change (fr_at ir = Exec b (i::rest) j) in At.
  change (scope_holds ge ir m) in Scope. change (copied_function f p = Some n) in CopyOk.
  pose proof (copied_function_spec _ _ _ CopyOk) as Def.
  change (LocatedLive.ready f D (fr_at ir)) in Here. rewrite At in Here.
  inversion Here as [| |blk k ins Found Reach Suffix Bound [_ Defined]]; subst b j ins.
  pose proof (point_site_exec _ _ _ _ (b_jump blk) Found Bound) as Point. rewrite Suffix, <- At in Point.
  destruct (skipn_cons _ _ _ _ _ Suffix) as (Nth & _).
  pose proof (operand_at md ir _ _ Valid Member Reach Point blk k i p Found Nth eq_refl
    (or_introl eq_refl) ltac:(change (once_has (single_definitions f) p = true); unfold once_has; now rewrite Def)) as Dom.
  destruct (dominating_replays _ _ _ _ _ _ _ Scope Point Def eq_refl Dom)
    as (old & mem & out & locals & after & Step & Result & _).
  destruct Dom as (s & d & _ & Pos & Before).
  assert (Use : needed f pt p).
  { apply operand. change (In p (next_uses (fr_at ir))). rewrite At. now left. }
  transitivity (lookup p e); [exact (eq_sym (Agree p (conj (Defined _ _ _ Pos Before) Use)))|].
  cbn [inst_step op_arg_classes map2_option value_x] in Step. rewrite GlobalOk in Step.
  injection Step as <- _ _. rewrite lookup_put_same in Result. exact (eq_sym Result).
Qed.
