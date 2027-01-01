(** A fixed child can free an object while its variadic caller waits.
    The [[thunk]] restores the child’s frame. Both executions take the
    same local step and keep every suspended caller. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64Procedure Amd64File
  Amd64Compiled Amd64AuditCompiler Located LocatedAllocation Gimso SelectTerms SelectRep SelectDriver
  SelectInv SelectRouting SelectFamilies SelectReturn SelectCrossEdge FunctionImage OpenLocated.
From Backend Require OpenIR ColdRequest BufferedFree BufferedOrigin BufferedLibraryTransmit BufferEntry BufferedAccess
  ConvertedChild ConvertedScalar ConvertedInvoke ConvertedDelivery ConvertedLive MissEntry
  RemoteReturn RemoteReplay RemoteSnapshot RemoteWide ImageViews ImagePolicy SelectRun SelectRuntime
  LinkedIR NextChoice DirectManifest Joint JointInvariant SendCut LibraryChoice LibraryFree LibraryOffer.
Import ListNotations.

Section Image.
Context {extra : list Values.ptr} {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Variable ys : list Values.word.
Variable incoming : call_site.
Let how := BufferedOrigin.packet ys (call_arguments c).
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Variable library : id -> LibraryOffer.manifest.
Variable root : id.
Variable first : function_call.
Variable Linker : image_linked files locate units relocate.
Hypothesis Gates : SendCut.image_facts (extra:=extra) raw V providers locate units relocate root first.
Variable marks : id -> bool.
Variable provide : id -> name -> bool.
Hypothesis Supply : Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks root first.

(** A free instruction alone does not select a helper. The image must
    also place the getter and implementation outside its compiled code. *)
Definition accepts x := LibraryChoice.enabled raw locate relocate V providers library i && fam_free md x.

Section Loaded.
Context {loader : option ColdRequest.snapshot}.
Variable effect : OpenIR.effect.
Let result := ConvertedDelivery.returned effect w ge incoming.
Hypothesis Facts : SendCut.image_with (loader:=loader) (extra:=extra) raw V providers locate units relocate root first.
Hypothesis Available : Joint.Supply_with (loader:=loader) (extra:=extra) raw units V providers locate relocate library provide marks root first.
Theorem row_with K flags words ctx :
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how ->
  MissEntry.entry w md c K flags incoming ys words ctx ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) ->
    SelectRun.leaves (policy_of mode) = ImagePolicy.leaves files locate relocate i ->
    forall x l pc u, site os md x l pc -> ConvertedInvoke.nested effect w md os a ge c ys c l pc u ->
    accepts x = true -> run_by mode (OutsideStep:=effect) BufferEntry.owned result ge (layout_of md) (cuts os md)
      (ConvertedChild.combined effect w md os a mode ge c ys incoming) c false l pc u.
Proof.
  intros (Called & _ & [Source _] & Honest & _ & _ & Frame0 & _) Miss os a mode Built Listing Policy x l pc u Site
    (_ & Nonempty & Actual & Replay & Account & Bank & Back & Roots & Live & Start & base & Anchor & Phase & Direct) Accepted.
  pose proof (proj2 (proj2 (Available i D c how Called Frame0 Source)) x (proj1 Site)) as Grant.
  unfold Joint.grant_roots,Joint.choose_route in Grant. cbv zeta in Grant. fold files A md in Grant.
  unfold accepts in Accepted. rewrite Accepted in Grant. apply andb_true_iff in Accepted as [On Free].
  assert (Away : free_at files locate units relocate i).
  { unfold LibraryChoice.enabled in On. destruct (library i free_name) as [r|]; [|discriminate].
    destruct (DirectManifest.owner providers free_name); [discriminate|].
    exact (LibraryFree.routing files locate relocate i w units r On). }
  destruct Facts as (Good & _ & _ & _ & _ & _ & Op).
  destruct (Good i) as (Vld & [Plain Reads] & _ & Env).
  assert (Program : program_ok md ge) by exact (conj Vld (conj Plain (conj Reads (environment_base _ _ _ Env)))).
  pose proof (proj1 (proj1 Miss)) as Public.
  destruct (ConvertedChild.setup _ _ _ a _ _ _ _ _ _ _ _ _ Miss Anchor) as [Setup (apc & Address & Found)].
  set (current := fun z p v => z = l /\ p = pc /\ v = u).
  set (replay := RemoteReplay.replay LinkedIR.E_boundary md ge c ys).
  assert (Trace : BufferedLibraryTransmit.history w md os a ge c base current (RemoteReplay.replay effect md ge c ys) replay).
  { intros z p v (-> & -> & ->). refine (conj Program (conj Setup (conj (ex_intro _ apc (eq_trans (f_equal (line_at a) Address) Found))
      (conj Back (conj Roots (conj (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Miss Replay)) _)))))).
    intros next Steps. exact (conj (RemoteReplay.local _ _ _ _ _ _ _ _ Program Public Actual Steps)
      (RemoteReplay.local _ _ _ _ _ _ _ _ Program Public Replay Steps)). }
  refine (BufferedFree.row_access_effect raw locate units relocate V providers i D c effect Linker Honest os a mode Built Listing Policy
    base result (ConvertedChild.combined effect w md os a mode ge c ys incoming) current _ replay replay
    (ConvertedChild.local_exit effect w ge incoming) Trace
    (fun _ _ h => proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Miss h))
    (fun _ _ h => proj1 (RemoteReturn.history _ _ _ _ _ _ _ _ _ _ _ Program Miss h))
    x l pc u Site Start Phase (conj eq_refl (conj eq_refl eq_refl)) Account Bank Free (conj Away (conj (Op i) Grant)) _).
  intros mid call parent last Loc State Exec CS Fn m st y next Positioned Begin Step After Paid Ledger Spare Ready Map Current Resident Alive Same.
  pose proof (ConvertedScalar.level md parent l u (here _ _ _ _ _ _ _ _ State) Exec) as Before.
  pose proof (ConvertedScalar.level md parent next y (here _ _ _ _ _ _ _ _ Current) ltac:(intros; discriminate)) as Level.
  right. left. split; [exact Positioned|]. split; [reflexivity|].
  split; [change (lc_callers mid <> []); now rewrite CS|].
  split; [exact (RemoteReplay.advance _ _ _ _ _ _ _ Program Public (RemoteReplay.local _ _ _ _ _ _ _ _ Program Public Actual Loc)
    (located_core _ _ _ _ _ Step) (proj1 Paid) (proj1 After) (proj1 (proj2 After)))|].
  split; [exact After|]. split; [exact Ledger|]. split; [exact Spare|]. split; [exact Map|].
  split; [exact Resident|]. split; [exact Alive|]. split; [exact Begin|].
  exists base. split; [exact (ConvertedChild.keep _ _ _ _ _ _ _ _ _ Anchor Same)|].
  split; [apply running; eauto|]. unfold ConvertedInvoke.direct. rewrite Level,<- Before.
  change (lc_callers next) with (lc_callers mid). change (lf_fn (lc_frame next)) with (lf_fn (lc_frame mid)).
  rewrite CS,Fn. exact Direct.
Qed.
End Loaded.
Let effect := LinkedIR.E_link_roots extra L.
Let result := ConvertedDelivery.returned effect w ge incoming.
Definition row := @row_with None effect Gates Supply.

(** The remaining cases include calls whose image does not enable the
    free helper. They still need an independent route. *)
Theorem remaining K flags words ctx os (a : addresses (rt A) (output_lines os)) (mode : routing a) :
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first i D c how ->
  MissEntry.entry w md c K flags incoming ys words ctx ->
  force_pieces (Regs.module_code_allocated md) = Some os ->
  A = File md (output_lines os) (rt A) a ge (table A) ->
  SelectRun.leaves (policy_of mode) = ImagePolicy.leaves files locate relocate i ->
  (forall x l p u, site os md x l p -> SelectRouting.reaches mode c p u -> cuts os md p = true ->
    ConvertedInvoke.nested effect w md os a ge c ys c l p u -> RemoteWide.child_with_stores x = false ->
    accepts x = false -> run_by mode (OutsideStep:=effect) BufferEntry.owned result ge (layout_of md) (cuts os md)
      (ConvertedChild.combined effect w md os a mode ge c ys incoming) c false l p u) ->
  RemoteWide.remaining_with_stores effect w md os a mode ge c ys incoming.
Proof.
  intros Entry Miss Built Listing Policy Other x l p u Site Reach Cut Child Case.
  destruct (accepts x) eqn:Test.
  - exact (row K flags words ctx Entry Miss os a mode Built Listing Policy x l p u Site Child Test).
  - exact (Other x l p u Site Reach Cut Child Case Test).
Qed.
End Image.
