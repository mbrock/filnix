(** A bounds check has a success path and several branches to
    a failure handler. We follow the success path and record
    the facts at each branch separately. The handler must be
    safe even for the first branch, before the check has
    established permission to access the object.

    Each instruction receives the facts that its predecessor
    left behind. A later load can overwrite the pointer when
    the program has finished using it. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64AuditDecode Amd64AuditTable Amd64EmitLinear.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section Path.
Context {A : Type} (step : nat -> A -> opcode -> option A).

Definition advance pc (pre : A) l :=
  match line_transfer step pc pre l with
  | Some (post,[None]) => Some (post,[])
  | Some (post,[Some target;None]) => Some (post,[(target,post)])
  | _ => None
  end.

Fixpoint path_rows pc pre lines :
    option (list (option A) * list (string * A) * A) :=
  match lines with
  | [] => Some ([],[],pre)
  | l :: rest =>
      match advance pc pre l with
      | None => None
      | Some (next,side) =>
          option_map (fun '(rows,exits,post) => (Some pre :: rows,side ++ exits,post))
            (path_rows (S pc) next rest)
      end
  end.

Lemma path_append pc pre xs rows exits mid ys more later post :
  path_rows pc pre xs = Some (rows,exits,mid) ->
  path_rows (pc + List.length xs) mid ys = Some (more,later,post) ->
  path_rows pc pre (xs ++ ys) = Some (rows ++ more,exits ++ later,post).
Proof.
  revert pc pre rows exits. induction xs as [|l xs IH]; intros pc pre rows exits First Next.
  - cbn [path_rows] in First. injection First as <- <- <-. now rewrite Nat.add_0_r in Next.
  - cbn [path_rows] in First.
    destruct (advance _ _ _) as [[k side]|] eqn:One; [|discriminate].
    destruct (path_rows _ _ _) as [[[tail out] result]|] eqn:Tail; [|discriminate].
    injection First as <- <- ->. cbn [app path_rows]. rewrite One.
    cbn [List.length] in Next. rewrite Nat.add_succ_r in Next.
    rewrite (IH _ _ _ _ Tail Next). cbn [option_map]. now rewrite app_assoc.
Qed.

Lemma straight_path pc pre lines rows post :
  linear_rows step pc pre lines = Some (rows,post) ->
  path_rows pc pre lines = Some (rows,[],post).
Proof.
  revert pc pre rows. induction lines as [|l lines IH]; intros pc pre rows Made.
  - injection Made as <- <-. reflexivity.
  - cbn [linear_rows] in Made.
    destruct (line_transfer _ _ _ _) as [[k [|[t|] [|x rest]]]|] eqn:One; try discriminate.
    destruct (linear_rows _ _ _ _) as [[tail result]|] eqn:Tail; [|discriminate].
    injection Made as <- ->. cbn [path_rows]. unfold advance at 1.
    rewrite One, (IH _ _ _ Tail). reflexivity.
Qed.

(** ## Checking all outgoing edges

    An edge to a handler carries the facts from its own
    branch. The final fallthrough carries the facts from
    the end of the sequence. We check both against the
    table for the entire listing. *)

Context (weak : A -> A -> bool) (table : list (option A)) (code : list line).

Definition exits_checked (exits : list (string * A)) :=
  forallb (fun '(name,k) => checked_edge weak table k (label_pc code name)) exits.

Lemma advance_checked pc pre l next side :
  nth_error code pc = Some l ->
  advance pc pre l = Some (next,side) ->
  exits_checked side = true ->
  checked_edge weak table next (Some (S pc)) = true ->
  certified_line code weak step table pc pre = true.
Proof.
  intros Here One Out Fall. unfold certified_line. rewrite Here. unfold advance in One.
  destruct (line_transfer _ _ _ _) as [[k targets]|]; [|discriminate].
  destruct targets as [|[t|] rest]; try discriminate.
  - destruct rest as [|[u|] [|x xs]]; try discriminate. injection One as -> <-.
    cbn [forallb next_pc resume_pc]. now rewrite Fall.
  - destruct rest; try discriminate. injection One as -> <-.
    cbn [forallb next_pc resume_pc]. now rewrite Fall.
Qed.

Theorem path_checked pc pre lines rows exits post :
  (forall k, weak k k = true) ->
  path_rows pc pre lines = Some (rows,exits,post) ->
  placed code pc lines -> placed table pc rows ->
  exits_checked exits = true ->
  checked_edge weak table post (Some (pc + List.length lines)) = true ->
  List.length rows = List.length lines /\
  checked_edge weak table pre (Some pc) = true /\
  check_rows code weak step table pc rows = true.
Proof.
  intros Refl. revert pc pre rows exits.
  induction lines as [|l lines IH]; intros pc pre rows exits Made Code Rows Out End.
  - injection Made as <- <- <-. rewrite Nat.add_0_r in End. now repeat split.
  - cbn [path_rows] in Made.
    destruct (advance _ _ _) as [[k side]|] eqn:One; [|discriminate].
    destruct (path_rows _ _ _) as [[[tail out] result]|] eqn:Tail; [|discriminate].
    injection Made as <- <- ->. destruct Code as [Here Code]. destruct Rows as [Slot Rows].
    unfold exits_checked in Out. rewrite forallb_app, andb_true_iff in Out.
    cbn [List.length] in End. rewrite Nat.add_succ_r in End.
    destruct (IH _ _ _ _ Tail Code Rows (proj2 Out) End) as (Size & Edge & Checked).
    split; [exact (f_equal S Size)|]. split.
    + cbn [checked_edge]. now rewrite Slot, Refl.
    + cbn [check_rows]. now rewrite (advance_checked _ _ _ _ _ Here One (proj1 Out) Edge).
Qed.
End Path.
