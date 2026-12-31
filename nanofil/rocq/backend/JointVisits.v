(** A [[getter]] can enter another file without starting a new source
    function. We keep the caller's entry and record where the getter
    must return. The selected instruction also tells us which other
    crossings are possible at this address. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require DirectManifest NextChoice BufferEntry PacketDriver Push BufferedOrigin UniqueCheck ImagePolicy SelectRun.
From Backend Require JointFamilies JointInvariant JointPolicy JointLocalCalls ReturnRows.
Import ListNotations.
Local Open Scope string_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Crossings.
Context {count:nat}.
Context {pointer : JointInvariant.test count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let inv := JointInvariant.inv (extra:=extra) pointer raw locate units relocate V providers start first Linked Services.
Hypothesis Built : forall i, built (files i).
Hypothesis Visit : JointFamilies.GetVisit (extra:=extra) raw locate units relocate V providers start first.
Lemma classify log i p u j q v rest D c how :
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v -> inv rest i i D c how p u ->
  exists l, nth_error (code (files i)) p = Some l /\
    (JointInvariant.form raw V providers i D j q l u \/ JointInvariant.window pointer raw locate V providers i j q p l u).
Proof.
  intros (_ & _ & _ & op & suf & args & h & At & Step) [(_ & _ & _ & _ & Cur)|[Bad _]]; [|contradiction].
  destruct (JointPolicy.choose (private:=extra) raw locate units relocate V providers i D how
    (JointInvariant.policy (extra:=extra) pointer raw locate units relocate V providers start first i D) Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => PacketDriver.result (extra:=extra) raw V providers i D c)
    (JointInvariant.initial raw V providers i c) p u op suf args h j q v Cur At Step)
    as (accept & [[Bad _]|[[Kind _] _]] & _); [contradiction|].
  eexists. exact (conj At Kind).
Qed.
Theorem visits log i p u j q v rest D c how :
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v -> inv rest i i D c how p u ->
  forall l, nth_error (code (files i)) p = Some l -> JointInvariant.form raw V providers i D j q l u ->
  pushable files i p u /\
  Push.getter files locate V inv i p u j q v rest D c how /\
  Push.buffered_getter files locate V inv i p u j q v rest D c how /\
  exists l, nth_error (code (files i)) p = Some l /\ JointLocalCalls.form (extra:=extra) raw V providers locate relocate i D p u j q l.
Proof.
  intros Cross [(_ & (_ & _ & Prefix) & Entry & _ & Cur)|[Bad _]]; [|contradiction].
  pose proof Cross as (_ & _ & _ & op & suf & args & h & At & Step).
  destruct (JointPolicy.choose (private:=extra) raw locate units relocate V providers i D how
    (JointInvariant.policy (extra:=extra) pointer raw locate units relocate V providers start first i D) Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => PacketDriver.result (extra:=extra) raw V providers i D c)
    (JointInvariant.initial raw V providers i c) p u op suf args h j q v Cur At Step)
    as (accept & [[Bad _]|[[_ [Getter _]] _]] & _); [contradiction|].
  intros line LineAt Form. rewrite At in LineAt. injection LineAt as <-.
  pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Step)) as Away.
  assert (Room : pushable files i p u).
  { assert (Out : ImagePolicy.leaves files locate relocate i (Ins op suf args) u <> false).
    { unfold ImagePolicy.leaves. rewrite Away. discriminate. }
    unfold files in At. inversion Cur as [p0 u0 Body|p0 u0 op' suf' args' y Here Local]; subst.
    2: { unfold y in *. rewrite At in Here. injection Here as <- <- <-. exact (False_rect _ (Out Local)). }
    destruct Body as (_ & cut & rep & l & _ & _ & Tree).
    unfold SelectRouting.run_by in Tree. cbn [JointInvariant.mode JointPolicy.mode] in Tree.
    inversion Tree as [|l0 m0 p0 u0 name Here Move Tail|l0 p0 u0 op' suf' args' y Here Access Local Next Halted Progress|
      l0 p0 u0 op' suf' args' accept' y Here Access Leave Ask Resume]; subst; [rewrite At in Here; discriminate| |].
    - unfold y in *. rewrite At in Here. injection Here as <- <- <-. exact (False_rect _ (Out Local)).
    - unfold y in *. rewrite At in Here. injection Here as <- <- <-.
      destruct Ask as [[[Bad _]|(dst & pc & _ & Room & _)]|(service & No & _)];
        [contradiction|exact Room|discriminate (eq_trans (eq_sym Away) No)]. }
  assert (Get : forall n receive, getter_route files locate i j q n ->
    helper_form (Ins op suf args) = ins0 "call" [plt (getter_symbol (name_text n))] ->
    ReturnRows.requested raw V providers i D c how j n (Ins op suf args) u receive ->
    inv ((Suspend i (S p) D c receive,how)::rest) j i D c how q v).
  { intros n receive Route Line Ask. right. split; [exact (proj1 Route)|].
    exact (Visit i D c how log rest j q p _ u n receive v (Built i) (Built j) Entry Prefix Cross At Away Room
      (Getter n Line) Route Line Ask). }
  split; [exact Room|]. split.
  - intros n receive l Route Line Helper Ask. rewrite At in Line. injection Line as <-. apply (Get n receive Route Helper). now left.
  - split.
    + intros n receive Route Line Ask. rewrite At in Line. injection Line as -> -> ->.
      apply (Get n receive Route eq_refl). right. now split.
    + exists (Ins op suf args). split; [exact At|]. destruct Form as [Sym|[Plt|[Generic Named]]].
      * now left.
      * right. now left.
      * right. right. split; [exact Generic|now left].
Qed.
End Crossings.
End PrivateRoots.
