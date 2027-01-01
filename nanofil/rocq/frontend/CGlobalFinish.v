(** A C function can still need a return or a computed goto dispatcher
    after we have lowered its last statement. We show that these final
    blocks preserve the form of every global reference. *)
From Stdlib Require Import List String Bool ZArith Arith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLower CGlobalTerms CGlobalState CGlobalEmit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** Each load or comparison adds an instruction and yields a temporary
    that the next instruction can use as a clean operand. *)
Ltac dispatch_value :=
  match goal with
  | H : built ?s |- context [l_let ?k ?o ?a ?s] =>
    let R := fresh "R" in let x := fresh "x" in let u := fresh "u" in
    let C := fresh "C" in let B := fresh "B" in
    pose proof (let_value k o a s H ltac:(assemble) ltac:(assemble)) as R;
    destruct (l_let k o a s) as [x u]; cbn [fst snd] in R; destruct R as [C B]
  end.

Lemma cases ps v cls lbl s : built s -> clean v -> built (dispatch_cases ps v cls lbl s).
Proof.
  revert s. induction ps as [|[lo []] ps IH]; intros s B C; cbn [dispatch_cases].
  - apply finish; [exact B|assemble].
  - dispatch_value. apply IH; [apply start,finish; [apply label; assumption|assemble]|exact C].
  - dispatch_value. dispatch_value. apply IH; [apply start,finish; [apply label; assumption|assemble]|exact C].
Qed.

Lemma search fuel ps v sg cls lbl s : built s -> clean v ->
  built (dispatch_search_f fuel ps v sg cls lbl s).
Proof.
  revert ps s. induction fuel as [|f IH]; intros ps s B C; cbn [dispatch_search_f].
  - now apply cases.
  - destruct (Nat.ltb _ _); [|now apply cases]. destruct (list_split_at _ _).
    dispatch_value. apply IH; [apply start,IH|exact C]; [|exact C].
    apply start,finish; [apply label,label; assumption|assemble].
Qed.

Lemma dispatch cs v ty lbl s : built s -> clean v -> built (dispatch_switch cs v ty lbl s).
Proof.
  intros B C. unfold dispatch_switch. destruct cs; [apply finish; [exact B|assemble]|].
  destruct (Nat.leb _ _); [now apply cases|now apply search].
Qed.

(** The computed goto reads its selector from the slot saved by the
    body. Each address-taken label contributes one case to a switch
    whose default block traps. *)
Lemma computed s : built s -> built (computed_dispatch s).
Proof.
  intro B. unfold computed_dispatch. destruct (fs_computed_goto s) as [[[lbl slot] loc]|] eqn:G; [|exact B].
  pose proof (start lbl s B) as Entry.
  destruct B as (_ & _ & _ & _ & Slot). rewrite G in Slot. dispatch_value.
  match goal with |- built (let (_,_) := ?loop ?ns 1 ?u in _) =>
    assert (Labels : forall xs n st, built st -> built (snd (loop xs n st))) end.
  { induction xs as [|nm xs IH]; intros n st Good; [exact Good|]. cbn beta iota zeta.
    pose proof (goto_label nm st Good) as Next. destruct (l_goto_label nm st) as [l t].
    specialize (IH (n+1) t Next).
    match type of IH with built (snd ?p) => destruct p end. exact IH. }
  match goal with |- built (let (_,_) := ?loop ?ns 1 ?u in _) =>
    specialize (Labels ns 1 u ltac:(assumption)); destruct (loop ns 1 u) end.
  apply finish; [apply start,dispatch; [apply label; exact Labels|assumption]|assemble].
Qed.

(** Falling off the end emits only void or constant returns. The
    final jump check can fail, but success returns the input state. *)
Lemma zero ty s x u : built s -> zero_ret ty s = LOk x u -> built u.
Proof.
  intros B E. unfold zero_ret in E.
  repeat match type of E with (match ?v with _ => _ end) = _ => destruct v; try discriminate end.
  all: injection E as _ <-; apply finish; [exact B|assemble].
Qed.

Lemma fall ty s x u : built s -> fall_off ty s = LOk x u -> built u.
Proof.
  intros B E. unfold fall_off in E. destruct (fs_cur s); [exact (zero _ _ _ _ B E)|].
  injection E as _ <-. exact B.
Qed.

Lemma jumps s x u : vm_jumps_check s = LOk x u -> u = s.
Proof.
  unfold vm_jumps_check. generalize (fs_vm_gotos s).
  induction l as [|[[n scopes] loc] gs IH]; [now intros [= _ <-]|].
  cbn beta iota zeta. destruct (smap_find _ _); [|exact IH].
  destruct (negb _); [destruct (entered_cleanup _ _); discriminate|exact IH].
Qed.

Theorem final_state ty s x t y u : built s -> fall_off ty s = LOk x t ->
  vm_jumps_check (computed_dispatch t) = LOk y u -> built u.
Proof. intros B F J. rewrite (jumps _ _ _ J). apply computed. exact (fall _ _ _ _ B F). Qed.
