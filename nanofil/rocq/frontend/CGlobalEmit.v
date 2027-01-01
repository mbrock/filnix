(** The C function builder accumulates instructions in reverse order.
    Ending a block moves them into the finished list with the current
    phis and the new jump. Source records and naming hints can change
    without changing any of these operands. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CGlobalTerms CLowerGlobals CGlobalState.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma record r s : built s -> built (l_record r s).
Proof.
  intro H. unfold l_record. match goal with |- built (match ?p with _ => _ end) => destruct p end. exact H.
Qed.
Lemma named v a role s : built s -> built (l_name_value v a role s).
Proof.
  intro H. unfold l_name_value.
  repeat match goal with |- built (match ?x with _ => _ end) => destruct x; try exact H end.
  all: now apply record.
Qed.
Lemma names vs a role s : built s -> built (l_name_values vs a role s).
Proof.
  unfold l_name_values. revert s. induction vs as [|v vs IH]; intros s H; [exact H|].
  cbn [fold_left]. now apply IH,named.
Qed.
Lemma bind name b s : built s -> built (l_bind_ord name b s).
Proof.
  intro H. unfold l_bind_ord,l_binding_context. destruct b as [| |[]| |]; try exact H.
  - apply named,record. exact H.
  - destruct (nm_mem _ _); [exact H|apply record; exact H].
Qed.

Lemma fresh s : built s -> clean (fst (l_fresh s)) /\ built (snd (l_fresh s)).
Proof. intro H. split; [apply temporary|exact H]. Qed.
Lemma label s : built s -> built (snd (l_label s)).
Proof. intro H. exact H. Qed.
Lemma goto_label name s : built s -> built (snd (l_goto_label name s)).
Proof. intro H. unfold l_goto_label. destruct (smap_find _ _); exact H. Qed.

Lemma current lbl ps s : built s -> Forall clean (map snd ps) -> built (set_fs_cur (Some (lbl,ps)) s).
Proof. intros (B & P & _ & R) C. split; [exact B|split; [exact P|now split]]. Qed.
Lemma live s : built s -> built (l_ensure_live s).
Proof.
  intro H. unfold l_ensure_live. destruct (fs_cur s); [exact H|].
  pose proof (label _ H) as L. destruct (l_label s). apply current; [exact L|constructor].
Qed.
Lemma here s : built s -> built (snd (l_here s)).
Proof. intro H. unfold l_here. destruct (fs_cur _) as [[lbl ps]|]; now apply live. Qed.

Lemma emit i s : built s -> clean i -> built (l_emit i s).
Proof.
  intros H I. assert (S : built (l_stored_name i (l_ensure_live s))).
  { pose proof (live _ H) as L. unfold l_stored_name.
    repeat match goal with |- built (match ?x with _ => _ end) => destruct x; try exact L end.
    all: now apply named. }
  destruct S as (B & P & R). split; [exact B|split; [constructor; [exact I|exact P]|exact R]].
Qed.
Lemma add_alloc i s : built s -> clean i -> built (l_add_alloc i s).
Proof.
  intros (B & P & C & A & G) I. split; [exact B|split; [exact P|split; [exact C|]]].
  split; [constructor; [exact I|exact A]|exact G].
Qed.
Lemma finish j s : built s -> clean j -> built (l_term j s).
Proof.
  intros H J. pose proof (live _ H) as L. unfold l_term. remember (l_ensure_live s) as u.
  destruct (fs_cur u) as [[lbl ps]|] eqn:E; [|exact L]. destruct L as (B & P & C & R). rewrite E in C.
  split; [|split; [constructor|split; [exact I|exact R]]]. constructor; [|exact B].
  cbn [closed]. split; [exact C|split; [rewrite map_rev; apply Forall_rev; exact P|exact J]].
Qed.
Lemma start lbl s : built s -> built (l_start lbl s).
Proof.
  intro H. unfold l_start. apply current; [|constructor]. destruct (fs_cur s); [|exact H].
  apply finish; [exact H|unfold ir_goto; assemble].
Qed.
Lemma start_phi lbl phis s : built s -> Forall clean phis -> built (l_start_phi lbl phis s).
Proof.
  intros H P. apply current; [exact H|]. rewrite map_map. cbn [snd]. now rewrite map_id.
Qed.

Lemma let_value k op args s : built s -> clean op -> Forall clean args ->
  clean (fst (l_let k op args s)) /\ built (snd (l_let k op args s)).
Proof.
  intros H O A. pose proof (fresh _ H) as F. unfold l_let. destruct (l_fresh s) as [d u].
  destruct F as [D U]. split; [exact D|apply emit; [exact U|unfold ir_let; assemble]].
Qed.
Lemma offset a n s : built s -> clean a -> clean (fst (l_offset a n s)) /\ built (snd (l_offset a n s)).
Proof.
  intros H A. unfold l_offset. destruct (Z.eqb _ _); [now split|].
  apply let_value; [exact H|constructor|unfold ir_const; assemble].
Qed.
