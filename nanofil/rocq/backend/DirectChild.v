(** A direct call can resolve to a stronger definition in another file.
    We check the callee's entry against the file that supplies the
    definition, whether the caller received ordinary or buffered arguments. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Steps ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require DirectManifest NextChoice Push BufferedOrigin BufferedEvent UniqueCheck NativeEntry
  LinkedRows SelectReturn StructureCheck DirectEntry DirectGrants Joint Ownership StackWindow EntryCarry LibraryOffer.
From Backend Require JointInvariant RawReject OriginTarget OriginFixed.
Import ListNotations.
Local Open Scope Z_scope.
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
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable protected_leaf : id -> bool.
Hypothesis Pass : Joint.JointChecked raw units V providers locate relocate library provide protected_leaf = true.
Hypothesis Good : forall i, built (files i).
Hypothesis Place : placed files locate units relocate.
Hypothesis Laws : forall i, view_laws files V i.
Hypothesis Check : forallb (fun i => DirectEntry.check V first i (program (files i))) (Ownership.enumerate count) = true.
Hypothesis Runtime : Joint.RuntimeAtChild raw units V providers locate relocate start first.
Let entry := JointInvariant.entry raw locate units relocate V providers start first.
Lemma direct : forall i D c how p u j q site b xs m F thread d name,
  let A := files i in let B := files j in let w := active_world V i D in
  let k := address_of (addr A) (S p) in let child := invoke b xs m u k in
  entry i D c how -> pushable files i p u -> overrides files units i name j q ->
  direct_route L A B site b q ->
  (direct_ask w A c site b xs m p u F thread d name \/
   (BufferedOrigin.buffered c = true /\ BufferedOrigin.direct_ask w A c how site b xs m p u F thread d name)) ->
  entry_account files V L first j child BufferedOrigin.ordinary ->
  NativeEntry.called_at files locate units relocate V L start first j d child BufferedOrigin.ordinary ->
  SelectReturn.caller_pc (call_machine child) = k /\ locate k = Some (i,S p) /\
  entry j d child BufferedOrigin.ordinary.
Proof.
  intros i D c how p u j q site b xs m F thread d name A B w k child
    (Called & _ & _ & Honest & _ & Anchor & Frame & Space & _) Room Over Route Ask Account Reached.
  pose proof (RawReject.ordinary _ _ _ _ _ _ _ _ _ Pass _ _ _ _ _ _ Called) as Eq. subst how.
  assert (Honest2 : honest (active_world V j d) (rt B)).
  { apply (Runtime i D c BufferedOrigin.ordinary p u j q d child Frame Called); [|exact Reached].
    destruct Ask as [Ord|[Buf Ask]].
    - left. exists site,b,xs,m,F,thread,name. exact (conj eq_refl (conj Ord (conj Over Route))).
    - right. right. eexists. eapply BufferedEvent.public; eassumption. }
  assert (Send : BufferedOrigin.direct_ask w A c BufferedOrigin.ordinary site b xs m p u F thread d name).
  { destruct Ask as [Ask|[_ Ask]]; [|exact Ask].
    pose proof Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ready & _) & _).
    unfold BufferedOrigin.direct_ask. cbn zeta. rewrite BufferedOrigin.fast_fixed by exact (BufferedEvent.fixed _ _ _ Ready). exact Ask. }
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
  destruct (proj1 Account) as [Local Global].
  destruct (OriginTarget.cross V first i j D c A B site b xs m p u F thread d name
    (proj1 (forallb_forall _ _) Check j (Ownership.full _ j)) (Good j) Anchor Honest Send Found Fast (proj1 (proj2 Room))
    (EntryCarry.pending files V j D child Global) (requirements files V j D child (Laws j) Member Local)) as [Cross Anchor2].
  assert (Fixed : ready (active_world V j d) (program B) child).
  { refine (OriginFixed.cross_ready_without_sites V D i j (program A) (program B) c F child thread d (rt A)
      Valid Ready Honest Cross Base Loan Less Wire Enter Links Rows _ Args Reg).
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
  split; [exact Reached|]. split; [exact Account|]. split; [cbn [BufferedOrigin.source]; now rewrite Ad|].
  split; [exact Honest2|]. split.
  - change (line_at (addr B) (SelectReturn.caller_pc (call_machine child)) = None). rewrite PC,Cont. exact (proj2 Unique j (proj1 Over)).
  - split; [exact Anchor2|]. split; [exact (DirectGrants.down _ _ _ Frame Lim TLS Low Less Align)|].
    split; [exact (DirectEntry.inherit_space _ (active_world V j d) _ _ _ Enter Base Less eq_refl Space)|].
    split; [|congruence].
    unfold BufferedOrigin.lender. rewrite Off. eapply StackWindow.child; [exact Fixed|exact (proj1 Anchor2)|exact Enter|exact Base|exact Less|].
    destruct Frame as [->|(_ & _ & [_ High] & _)]; lia.
Qed.
End Image.
