(** A direct call can resolve to a stronger definition in another file.
    We check the callee's entry against the file that supplies the
    definition, whether the caller received ordinary or buffered arguments. *)
From Backend Require DirectManifest NextChoice BufferedOrigin BufferedEvent UniqueCheck SelectReturn
  StructureCheck DirectEntry DirectGrants Joint Ownership StackWindow EntryCarry JointFamilies
  FixedActivation BufferedChildTarget BufferedChildFixed BufferedBase BufferedAccess MissEntry BufferBody.
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Steps ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
Import ListNotations.
Local Open Scope Z_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Hypothesis Good : forall i, built (files i).
Hypothesis Place : placed files locate units relocate.
Hypothesis Laws : forall i, view_laws files V i.
Hypothesis Check : forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true.
Hypothesis Runtime : Joint.RuntimeAtChild_roots (extra:=extra) raw units V providers locate relocate start first.
Lemma source w A c how : FixedActivation.entry w A c how -> BufferedOrigin.fixed_buffer c = true ->
  BufferedBase.ready w (program A) c /\ BufferedOrigin.laws w (program A) c.
Proof.
  intros E Fixed. destruct (FixedActivation.activation _ _ _ _ E Fixed) as [_ R].
  split; [|exact (proj1 (proj1 R))]. split.
  - unfold BufferedOrigin.fixed_buffer in Fixed. apply Bool.andb_true_iff in Fixed as [B _].
    unfold BufferedOrigin.buffered. now rewrite B,Bool.orb_true_r.
  - exists how. split; [exact (proj1 E)|]. destruct how; [exact I|exact R].
Qed.
(** Only a file that supplies a callee needs to pass the entry inventory. *)
Definition targets i := forall j site b q, outside_name (program (files i)) (site_name site) ->
  direct_route L (files i) (files j) site b q -> DirectEntry.check V first j (program (files j)) = true.
Lemma access_with {loader}
    (Honesty : Joint.RuntimeAtChild_with (extra:=extra) (loader:=loader) raw units V providers locate relocate start first) :
  forall i D c how, targets i ->
  (FixedActivation.entry (active_world V i D) (files i) c how -> DirectGrants.frame first (call_machine c) ->
    BufferedAccess.ready (active_world V i D) (program (files i)) c /\ BufferedChildFixed.stores V D i (program (files i)) c) ->
  JointFamilies.DirectRow_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how.
Proof.
  intros i D c how Targets FixedEntry p u j q site b xs m F thread d name A B w k child
    Entry Room Over Route Ask Account Reached.
  destruct Entry as (Called & _ & Source & Honest & _ & Anchor & Frame & Space & _).
  destruct (FixedEntry Source Frame) as [Public Law].
  assert (Honest2 : honest (active_world V j d) (rt B)).
  { apply (Honesty i D c how p u j q d child Frame Called); [|exact Reached].
    destruct Ask as [Ord|[Buf Ask]].
    - left. exists site,b,xs,m,F,thread,name. exact (conj eq_refl (conj Ord (conj Over Route))).
    - right. right. eexists. eapply BufferedEvent.public; eassumption. }
  assert (Send : BufferedOrigin.direct_ask w A c how site b xs m p u F thread d name).
  { destruct Ask as [Ask|[_ Ask]]; [|exact Ask].
    pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ready & _) & _).
    pose proof (BufferedEvent.fixed _ _ _ Ready). pose proof (proj1 Public). congruence. }
  pose proof Send as (Table & _ & _ & _ & _ & (sig & Code & _ & Label) & Line & _ & _ & Cont & Wire & _ & Context & Enter &
    [(Valid & Ready & Base & Loan & Less & Links & Rows & Map) Args] & Reg).
  assert (Found : find_fn (env B) (site_name site) = Some (Semantics.Defined (callee b))).
  { destruct Route as [Link _]. change (L (env A) (site_name site) = Some (env B,callee b)) in Link.
    unfold L, NextChoice.links in Link.
    destruct (find_fn (env A) (site_name site)); [discriminate|]. destruct (owner (site_name site)) as [t|]; [|discriminate].
    destruct (find_fn (env (files t)) (site_name site)) as [[g|]|] eqn:Find; try discriminate. injection Link as Env Fun.
    change (env (files t) = env B) in Env. rewrite Env,Fun in Find. exact Find. }
  assert (Fast : exists tag x, fast_object (shared_world V) (site_name site) = Some (tag,x) /\
      symbol_name b = impl_symbol tag (name_text (site_name site))).
  { change (NextChoice.imports raw owner V i (site_name site) = Some b) in Table.
    unfold NextChoice.imports in Table. destruct (NextChoice.links _ _ _ _) as [[g f]|]; [|discriminate].
    destruct (fast_object _ _) as [[tag x]|].
    - injection Table as <-. exists tag,x. split; reflexivity.
    - destruct (_ && _)%bool; [|discriminate]. injection Table as <-. exfalso.
      exact (BufferedEvent.symbols _ _ _ (BufferedEvent.positive _ _ _ Code) Label). }
  pose proof (find_fn_in _ _ _ Found) as Member.
  change (In (IFunc (callee b)) (ge_module (env (files j)))) in Member.
  rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good j)))))) in Member.
  apply child_facts in Account as [Account Roots].
  destruct (proj1 Account) as [Local Global].
  destruct (BufferedChildTarget.cross V first i j D c how A B site b xs m p u F thread d name
    Public (Targets j site b q (proj1 (proj2 Send)) Route) (Good j) Anchor Honest Send Found Fast (proj1 (proj2 Room))
    (EntryCarry.pending files V j D child Global) (requirements files V j D child (Laws j) Member Local)) as [Cross Anchor2].
  assert (Fixed : ready (active_world V j d) (program B) child).
  { refine (BufferedChildFixed.cross_ready_without_sites V D i j (program A) (program B) c F child thread d (rt A)
      Valid Public Law Honest Cross Base Loan Less Wire Enter Links Rows _ Args Reg).
    split; [exact Map|]. destruct Context as (_ & _ & _ & _ & Words). now rewrite Base in Words. }
  assert (Unique : unique_line files locate i (S p)).
  { apply (UniqueCheck.unshared files locate units relocate i _ Place).
    - eapply Amd64File.returns_to; [exact Line|exact (proj1 Room)].
    - intros t r Share. pose proof (UniqueCheck.direct_spelling files locate units relocate i p _ name t r
        (StructureCheck.structure files i) (Good i) Share Line eq_refl). discriminate. }
  fold k child in Enter,Less,Cont. pose proof Enter as (PC & Low & Align & _ & _ & Lim & TLS & _). rewrite Base in Lim,TLS.
  split; [exact (eq_trans PC Cont)|]. split; [exact (proj1 Unique)|].
  pose proof (BufferedEvent.fixed _ _ _ Fixed) as Off. pose proof Off as Adapter.
  unfold BufferedOrigin.buffered in Adapter. apply Bool.orb_false_iff in Adapter as [Ad _].
  split; [exact Reached|]. split; [exact Account|]. split; [exact (FixedActivation.initial _ B child (FixedActivation.fast_admission _ B child Fixed))|].
  split; [exact Honest2|]. split.
  - change (line_at (addr B) (SelectReturn.caller_pc (call_machine child)) = None). rewrite PC,Cont. exact (proj2 Unique j (proj1 Over)).
  - split; [exact Anchor2|]. split; [exact (DirectGrants.down _ _ _ Frame Lim TLS Low Less Align)|].
    unfold BufferedOrigin.lender at 1. rewrite Off. split.
    { refine (DirectEntry.inherit_space _ (active_world V j d) _ _ (BufferedOrigin.lender c) Enter _ _ eq_refl eq_refl Space); now rewrite StackWindow.machine_of_lender. }
    split; [|split; [congruence|exact Roots]].
    unfold BufferedOrigin.lender at 2. rewrite Off. eapply StackWindow.child; [exact Fixed|rewrite StackWindow.machine_of_lender; exact (proj1 Anchor2)|exact Enter|exact Base|exact Less|].
    rewrite StackWindow.machine_of_lender.
    destruct Frame as [->|(_ & _ & [_ High] & _)]; lia.
Qed.

Definition direct_access := @access_with None Runtime.
Lemma direct_with {loader}
    (Honesty : Joint.RuntimeAtChild_with (extra:=extra) (loader:=loader) raw units V providers locate relocate start first) :
  forall i D c how, BufferedOrigin.fixed_buffer c = true ->
  JointFamilies.DirectRow_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how.
Proof.
  intros i D c how Fixed. apply (access_with Honesty).
  { intros j site b q _ _. exact (proj1 (forallb_forall _ _) Check j (Ownership.full _ j)). }
  intros Entry _.
  destruct (source _ _ _ _ Entry Fixed) as [Public Law].
  exact (conj (BufferedAccess.ordinary _ _ _ Public) (or_introl Law)).
Qed.

Definition direct := @direct_with None Runtime.

(** The converted prefix and the original packet travel together.
    The child gets the same stack loan as any other buffered call. *)
Lemma converted_access i D c K ro site ys words rc :
  FixedActivation.admission (at_file V start) (files start) first ->
  PacketRoot.adapter c = true -> MissEntry.entry (active_world V i D) (program (files i)) c K ro site ys words rc ->
  DirectGrants.frame first (call_machine c) ->
  BufferedAccess.ready (active_world V i D) (program (files i)) c /\ BufferedChildFixed.stores V D i (program (files i)) c.
Proof.
  intros Initial Test ((Parent & Label & _ & Public & Preserve & _) & _ & _ & _ & _ & _ & _ & _ & Upper & _ & _ &
    (Low & Apart & Pages) & _ & Parents & _).
  intro Frame. split.
  - assert (Buffered : BufferedOrigin.buffered c = true) by (unfold BufferedOrigin.buffered; now rewrite Test).
    exact (conj Buffered (conj Preserve (conj (conj Low (conj Apart (conj Pages
      (conj (BufferBody.arrays_at_entry _ _ _ Public) Upper)))) (conj (ex_intro _ K Parents) (or_intror (conj Label Public)))))).
  - right. exists start,(files start),first. split; [exact Initial|]. destruct Frame as [Same|(_ & Same & _)]; congruence.
Qed.

Lemma converted_with {loader}
    (Honesty : Joint.RuntimeAtChild_with (extra:=extra) (loader:=loader) raw units V providers locate relocate start first)
    i D c K ro site ys words rc : targets i ->
  FixedActivation.admission (at_file V start) (files start) first ->
  PacketRoot.adapter c = true -> MissEntry.entry (active_world V i D) (program (files i)) c K ro site ys words rc ->
  JointFamilies.DirectRow_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c
    (BufferedOrigin.packet ys (call_arguments c)).
Proof.
  intros Targets Initial Test Entry. apply (access_with Honesty); [exact Targets|]. intros _.
  exact (converted_access i D c K ro site ys words rc Initial Test Entry).
Qed.
Definition converted := @converted_with None Runtime.
End Image.
End PrivateRoots.
