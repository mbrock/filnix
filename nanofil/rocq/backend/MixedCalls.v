(** A function may call a variadic neighbour by name and also call
    through a pointer. A fast pointer call can return before the caller
    saves the result's [[lower]]. A named call must finish that work
    before it reaches the next instruction. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64ProcedureLoop Amd64File SelectTerms SelectCrossEdge FunctionImage ImageViews SelectDriver.
From Backend Require Joint JointFamilies Indirect LocalRule LocalRows LocalSafety Rows
  LibraryOffer Sites SiteMarks MarkRoute BufferedComplete.
Section Image.
Context {extra : list Values.ptr} {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable pointer : JointFamilies.test count.
Variable abort : Indirect.decoder.
Let local := LocalRule.arm raw units relocate V providers.
Definition arms := JointFamilies.Tests count local pointer abort.
Let both := JointFamilies.dyn arms.
Hypothesis Need : Indirect.requires_roots raw locate V providers extra marks abort pointer.

(** The pointer test may accept fewer calls than the inventory permits.
    We need its inventory only when the test accepts a call. *)
Lemma inventory i os x : pointer i os x = true ->
  exists T, Sites.full raw V providers locate marks T i os x = true.
Proof.
  intro Hit. destruct (Need (ex_intro _ i (ex_intro _ os (ex_intro _ x Hit)))) as (T & _ & _ & _ & _ & Check).
  exists T. exact (proj1 (Check i os x Hit)).
Qed.

(** The pending alternative in [Rows.fixed] requires the pointer test
    on the very same item. The result type alone cannot enable it. *)
Lemma separate i os x : local i os x = true -> pointer i os x = false.
Proof.
  intro Named. destruct (pointer i os x) eqn:Hit; [|reflexivity].
  destruct (inventory i os x Hit) as [T Test].
  rewrite (LocalRule.separate raw units relocate V providers i os x locate marks T Named) in Test. discriminate.
Qed.

Hypothesis Gates : LocalRule.Gates_by raw locate units relocate V providers marks library provide both.
Lemma conditions : JointFamilies.conditions (extra:=extra) arms raw locate units relocate V providers library provide marks.
Proof.
  destruct Gates as [Good Checked]. split.
  - split; [exact Checked|]. intros i os n d args a idx p f pl rc ord eb off Act Miss.
    unfold JointFamilies.dyn. apply orb_false_iff. split; [eapply LocalRule.missing; eassumption|].
    change (pointer i os (Item p f pl rc (Instruction ord eb off (EPlain idx (PAbi a)))) = false).
    destruct (pointer _ _ _) eqn:Hit; [|reflexivity].
    destruct (inventory _ _ _ Hit) as [T Test].
    pose proof (SiteMarks.named raw locate V providers marks T abort i os n d args a idx p f pl rc ord eb off Act Miss) as No.
    cbn [JointFamilies.dyn JointFamilies.local JointFamilies.ptr Joint.disabled orb] in No. congruence.
  - split; [exact (LocalRule.raw_call raw units relocate V providers)|].
    split; [|exact (conj separate Need)]. apply MarkRoute.combine.
    + exact (LocalRule.routed raw units relocate V providers marks Good).
    + intros i os n op a idx p f pl rc ord eb off k Act Hit Own Absent.
      destruct (inventory _ _ _ Hit) as [T Test].
      exact (SiteMarks.routed raw locate V providers marks T _ _ _ Test _ _ Own Absent).
Qed.

Variable start : id.
Variable first : function_call.
Hypothesis Words : LocalSafety.words raw units relocate V providers.

(** The pointer proof supplies only the calls its own test accepts.
    All three caller entries use that test for the return cursor, even
    when the instruction dispatcher also accepts named calls. *)
Theorem handlers linked services :
  Rows.handles (extra:=extra) pointer raw locate units relocate V providers start first linked services pointer ->
  Rows.handles (extra:=extra) pointer raw locate units relocate V providers start first linked services both.
Proof.
  intros (PF & PA & PB).
  destruct (LocalRows.handles (extra:=extra) raw locate units relocate V providers marks library provide start first linked services
    pointer both Gates Words) as (F & A & B).
  split; [|split].
  - intros i D c os U md ge w Entry Ready Build a m Eq Policy x l pc u Site Cut Reach Track Hit.
    apply orb_true_iff in Hit as [Hit|Hit]; [eapply F|eapply PF]; eassumption.
  - intros i D c Test os U md ge w Entry Build a m Eq Policy x l pc u inner Site Cut Reach Start Current Path Ledger Hit.
    apply orb_true_iff in Hit as [Hit|Hit]; [eapply A|eapply PA]; eassumption.
  - intros i D c how os U Entry Test Ready Build a m Eq Policy x l pc u inner Site Cut Reach Start Current Path Ledger Hit.
    apply orb_true_iff in Hit as [Hit|Hit]; [eapply B|eapply PB]; eassumption.
Qed.

(** The image proof needs the call rules before it can construct the
    return cursor. The buffered case supplies the last step once the
    loader and the runtime have met their other obligations. *)
Theorem combine :
  (forall linked services, Rows.handles (extra:=extra) pointer raw locate units relocate V providers start first linked services pointer) ->
  JointFamilies.conditions (extra:=extra) arms raw locate units relocate V providers library provide marks /\
  (forall linked services, Rows.handles (extra:=extra) pointer raw locate units relocate V providers start first linked services both) /\
  (JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks start first ->
   JointFamilies.FixedRows (extra:=extra) arms raw locate units relocate V providers start first).
Proof.
  intro Pointer. pose proof (fun linked services => handlers linked services (Pointer linked services)) as All.
  split; [exact conditions|]. split; [exact All|]. intro Early.
  exact (BufferedComplete.fixed (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first Early
    (fun linked services => proj2 (proj2 (All linked services)))).
Qed.
End Image.
