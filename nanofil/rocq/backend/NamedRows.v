(** A declaration alone cannot put a generic [[fast-generic-convention|adapter]]
    in the caller's table. We relate the table lookup to an instruction
    in a block of the calling file. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Syntax.
From Backend Require Import SelectCrossEdge FunctionImage SelectRuntime ImageViews NextChoice.

Lemma used md n : named md n = true <-> exists f b d args,
  In (IFunc f) md /\ In b (fn_blocks f) /\ In (Call d (Global n) args) (b_insts b).
Proof.
  unfold named. split.
  - intro H. apply existsb_exists in H as [item [M H]]. destruct item; try discriminate.
    apply existsb_exists in H as [b [B H]]. apply existsb_exists in H as [op [I H]].
    destruct op; try discriminate.
    match type of H with context [match ?t with _ => _ end] => destruct t end; try discriminate.
    apply term_eqb_eq in H. subst. do 4 eexists. exact (conj M (conj B I)).
  - intros (f & b & d & args & M & B & I). apply existsb_exists. exists (IFunc f). split; [exact M|].
    apply existsb_exists. exists b. split; [exact B|]. apply existsb_exists.
    exists (Call d (Global n) args). split; [exact I|apply term_eqb_refl].
Qed.

(** When the provider has no fast entry, a named call and a linked
    variadic definition are necessary and sufficient for an import. *)
Lemma generic_only count files owner (V : @views count) i n :
  fast_object (at_file V i) n = None ->
  (exists row, imports files owner V i n = Some row) <->
  (exists ge f, links files owner (env (files i)) n = Some (ge,f) /\ variadic_func f = true) /\
  exists f b d args, In (IFunc f) (program (files i)) /\ In b (fn_blocks f) /\ In (Call d (Global n) args) (b_insts b).
Proof.
  intro Fast. rewrite <- used. unfold imports. rewrite Fast.
  destruct (links _ _ _ _) as [[ge f]|].
  - split.
    + intros [r T]. destruct (variadic_func f && named (program (files i)) n) eqn:Both; [|discriminate].
      apply andb_true_iff in Both as [Var N]. split; [exists ge,f;auto|exact N].
    + intros [(g & h & Eq & Var) N]. injection Eq as <- <-. rewrite Var,N. eexists. reflexivity.
  - split; [intros [? H]|intros [(? & ? & H & _) _]]; discriminate.
Qed.
