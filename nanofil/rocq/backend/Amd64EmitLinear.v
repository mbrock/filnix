(** We produce the rows for a straight sequence of assembly
    instructions from the facts at its first line. Each step
    supplies the facts at the next line. A fragment ends with
    a single obligation for the edge to its continuation.

    We keep that last edge explicit. The next block can ask
    for fewer facts when several paths meet at its label. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64AuditDecode Amd64AuditTable.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Fixpoint placed {X : Type} (whole : list X) pc part :=
  match part with
  | [] => True
  | x :: xs => nth_error whole pc = Some x /\ placed whole (S pc) xs
  end.

Lemma placed_append {X : Type} (whole : list X) pc xs ys :
  placed whole pc (xs ++ ys) <->
  placed whole pc xs /\ placed whole (pc + List.length xs) ys.
Proof.
  revert pc. induction xs; intro pc; cbn [placed app List.length].
  - rewrite Nat.add_0_r. tauto.
  - rewrite Nat.add_succ_r, IHxs. tauto.
Qed.

Lemma placed_slice {X : Type} (xs ys zs : list X) :
  placed (xs ++ ys ++ zs) (List.length xs) ys.
Proof.
  assert (At : forall pc whole,
    skipn pc whole = ys ++ zs -> placed whole pc ys).
  { induction ys as [|y ys IH]; intros pc whole Tail; [exact I|].
    split.
    - rewrite <- (Nat.add_0_r pc), <- nth_error_skipn, Tail. reflexivity.
    - apply IH. rewrite <- Nat.add_1_l, <- skipn_skipn, Tail. reflexivity. }
  apply At. now rewrite skipn_app, skipn_all, Nat.sub_diag.
Qed.

(** ## Producing rows

    The producer stops when it encounters an instruction with
    another exit or one for which the transfer fails. Successful
    production fixes both the rows and the facts that leave the
    fragment. *)

Section Linear.
Context {A : Type} (step : nat -> A -> opcode -> option A).

Fixpoint linear_rows pc pre (lines : list line) : option (list (option A) * A) :=
  match lines with
  | [] => Some ([],pre)
  | l :: rest =>
      match line_transfer step pc pre l with
      | Some (next,[None]) =>
          option_map (fun '(rows,post) => (Some pre :: rows,post))
            (linear_rows (S pc) next rest)
      | _ => None
      end
  end.

Lemma linear_append pc pre xs rows mid ys more post :
  linear_rows pc pre xs = Some (rows,mid) ->
  linear_rows (pc + List.length xs) mid ys = Some (more,post) ->
  linear_rows pc pre (xs ++ ys) = Some (rows ++ more,post).
Proof.
  revert pc pre rows. induction xs as [|l xs IH]; intros pc pre rows First Next.
  - cbn [linear_rows] in First. injection First as <- <-.
    now rewrite Nat.add_0_r in Next.
  - cbn [linear_rows] in First.
    destruct (line_transfer _ _ _ _) as [[k [|[name|] [|x rest]]]|] eqn:One;
      try discriminate.
    destruct (linear_rows _ _ _) as [[tail result]|] eqn:Tail; [|discriminate].
    injection First as <- ->. cbn [app linear_rows]. rewrite One.
    cbn [List.length] in Next. rewrite Nat.add_succ_r in Next.
    now rewrite (IH _ _ _ Tail Next).
Qed.

(** ## Checking the rows

    Both the instructions and the proposed rows must occupy
    their actual positions. We prove that every internal edge
    checks and that the first row accepts the incoming facts. *)

Theorem linear_checked weak table code pc pre lines rows post :
  (forall k, weak k k = true) ->
  linear_rows pc pre lines = Some (rows,post) ->
  placed code pc lines -> placed table pc rows ->
  checked_edge weak table post (Some (pc + List.length lines)) = true ->
  List.length rows = List.length lines /\
  checked_edge weak table pre (Some pc) = true /\
  check_rows code weak step table pc rows = true.
Proof.
  intros Refl. revert pc pre rows. induction lines as [|l lines IH];
    intros pc pre rows Build Code Rows Exit.
  - cbn [linear_rows] in Build. injection Build as <- <-.
    rewrite Nat.add_0_r in Exit. now repeat split.
  - cbn [linear_rows] in Build.
    destruct (line_transfer _ _ _ _) as [[k [|[name|] [|x rest]]]|] eqn:One;
      try discriminate.
    destruct (linear_rows _ _ _) as [[tail result]|] eqn:Tail; [|discriminate].
    injection Build as <- ->. destruct Code as [Here Code]. destruct Rows as [Slot Rows].
    cbn [List.length] in Exit. rewrite Nat.add_succ_r in Exit.
    destruct (IH _ _ _ Tail Code Rows Exit) as (Size & Edge & Checked).
    split; [exact (f_equal S Size)|]. split.
    + cbn [checked_edge]. now rewrite Slot, Refl.
    + cbn [check_rows]. unfold certified_line. rewrite Here, One.
      cbn [forallb next_pc resume_pc]. now rewrite Edge.
Qed.
End Linear.
