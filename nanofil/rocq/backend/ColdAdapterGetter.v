(** The adapter keeps its public caller's stack while it asks another
    file for an address. An ordinary [[getter]] borrows that stack.
    A getter that relocates a table also needs the path from entry to
    the frame whose roots it reads. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64AuditDecode Amd64Checks Amd64Labels Located Gimso SelectTerms
  SelectCrossEdge FunctionImage ImageViews SelectRep SelectDriver SelectInv SelectRouting
  SelectGetterForm SelectGetterRun DirectGetter.
From Backend Require ImageGet ImagePolicy SelectRuntime SelectFamilies SelectRun OpenLocated
  JointInvariant BufferedOrigin NextChoice DirectManifest PacketRoot AdapterSplit
  RootGetCore RootGetRun RootFunction RootData RootCross SendCut ColdFixedGetter ColdAlternative ColdCarry
  ColdLinked ColdChosen ColdRequest Frozen ImageEnvironment JointPolicy JointGetter PacketTransfer.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section Image.
Context {extra : list Values.ptr} {count:nat}.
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
Let E := ColdLinked.framed extra (NextChoice.links files owner).
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : SelectRuntime.footprint.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Let provide := ColdAlternative.provided files locate relocate V T data hs storage frames gs i.
Let plain := DirectGetter.provided files locate relocate V i.
Variable c : function_call.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable m : routing a.
Variable pointer : JointInvariant.test count.
Variable evidence : @SendCut.evidence count.
Let route := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D pointer evidence.
Let mode := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary route Linked (Services i).
Hypothesis History : ColdFixedGetter.history (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D BufferedOrigin.ordinary c.
Hypothesis Entry : JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary.

Lemma imported {result} n rep l : PacketRoot.adapter c = true -> code A = output_lines os -> policy_of m = policy_of mode ->
  supply files locate relocate V i D (BufferedOrigin.lender c) plain -> provide n = true ->
  imported_ok md n = true -> copies_global md n -> OpenLocated.open_reached E md ge c l ->
  RootGetCore.at_state E result w md os a ge m c n true rep l.
Proof.
  intros Test Code Policy Supply Bind Import Copy Path p u K ro arr s line run Valid Built Unique Env Honest Ready Out Reach At Size Room State Roots Keep Continue.
  destruct (imported_copy md os n Valid Built Import) as [Kind Missing]. specialize (Kind Copy).
  assert (Function : forall base, SelectRuntime.function_lower w n = Some base -> Term.lookup n (ge_globals ge) = Some (mkPtr base (Fn n))).
  { intros b Row. assert (Agree : agrees (at_file V i) ge n = true).
    { unfold provide,ColdAlternative.provided in Bind. apply orb_true_iff in Bind as [Lib|Check].
      - exact (proj1 (andb_prop _ _ Lib)).
      - exact (proj1 (andb_prop _ _ Check)). }
    unfold agrees in Agree. change (SelectRuntime.function_lower (at_file V i) n = Some b) in Row. rewrite Row in Agree.
    destruct (SelectRuntime.imported_data _ _); [discriminate|].
    destruct (Term.lookup _ _) as [[v cap]|]; [|discriminate]. destruct cap; try discriminate.
    rewrite !andb_true_iff,Z.eqb_eq in Agree. destruct Agree as [[_ ->] NameEq]. apply term_eqb_eq in NameEq. now subst. }
  destruct (SelectRun.leaves (policy_of m) line u) eqn:Away.
  2: { destruct (RootFunction.classify _ _ _ n Ready Kind) as [[Data Row]|Fn].
    - destruct Room as (Range & Align & Limit & Low & Sep & Access).
      exact (RootData.call (E:=E) (result:=result) w md a m ge rep c l p u n K ro arr Ready Honest ltac:(exists os; auto) Out Env Data Row Reach At Away Missing (conj Low (proj2 Range)) Align State Roots Continue).
    - exact (RootFunction.call w md a m ge rep c l p u n K ro arr Ready Honest Fn Function At Away Missing Room State Roots Keep Continue). }
  assert (Send : exists accept, SelectRun.request (policy_of mode) c p line u accept /\
    forall t, accept t -> SelectGetterRoots.getter_return w md ge (PacketTransfer.physical c) n u l K ro t).
  { unfold reaches in Reach. rewrite Policy in Reach,Away. rewrite <- Code in Missing,At,Size.
    destruct (plain n) eqn:Old.
    - destruct (RootCross.remote (extra:=extra) (pointer:=pointer) (loader:=loader) raw locate units relocate V providers start first i D
        true evidence c plain n p u l K ro arr Linked (Services i)
        (fun j q accept Route => JointGetter.give_chosen (extra:=extra) (loader:=loader) raw units V providers locate relocate start first true evidence
          i D c BufferedOrigin.ordinary j q p line u n accept Route eq_refl)
        Honest Env Test Ready Supply Old Kind Missing Function At Size Away Room State Roots Keep) as (accept & Request & Resume).
      exists accept. split; [|exact Resume].
      exact (ColdChosen.previous (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D pointer evidence _ _ _ _ _ _ Request).
    - assert (Lend : BufferedOrigin.lender c = PacketTransfer.physical c) by (unfold BufferedOrigin.lender,BufferedOrigin.buffered; now rewrite Test).
      rewrite <- Lend in Keep |- *.
      eexists. split; [|exact (fun _ H => H)].
      exact (ColdFixedGetter.send (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D pointer evidence
        BufferedOrigin.ordinary c p u n l K ro arr History Entry Reach Env Honest Old Bind Kind Missing At Size Away
        (ColdCarry.ordinary extra raw V providers i c l Path) Room State Roots Keep). }
  destruct Send as (accept & Request & Resume).
  apply as_tree. eapply SelectRun.transfer; [exact At| |exact Away|rewrite Policy; exact Request|].
  - exists (Basic (Invoke (getter_symbol (name_text n)))). split.
    + unfold file_decode. change (local_call _ _) with (label_pc (output_lines os) (getter_symbol (name_text n))). now rewrite Missing.
    + intros q len need Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
      destruct Room as (Range & Align & Limit & Low & Sep & Access).
      left. left. fold (stack u). rewrite wrap_small; [unfold stack_slack; lia|]. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia.
  - intros t Accepted _. exists l. split; [apply OpenLocated.lift_run,rt_refl|]. apply as_tree. exact (Continue t (Resume t Accepted)).
Qed.

Theorem row : RootGetCore.local -> FunctionImage.built A -> PacketRoot.adapter c = true ->
  force_pieces (module_code_allocated md) = Some os -> policy_of m = policy_of mode ->
  AdapterSplit.with_effect raw V providers i D c os a m E (fun x => accepts provide os md x = true /\
    supply files locate relocate V i D (BufferedOrigin.lender c) plain).
Proof.
  intros Local (_ & _ & (out & Build & Code & Unique) & Env) Test Built Policy
    x l p u inner Site Cut Reach _ Now Path Bank [Check Supply].
  pose proof Entry as (_ & _ & _ & Honest & _).
  change (force_pieces (module_code_allocated md) = Some out) in Build.
  rewrite Built in Build. injection Build as <-. rewrite Code in Unique.
  unfold accepts in Check. rewrite !andb_true_iff in Check. destruct Check as [[Get Visible] Remote].
  refine (RootGetRun.row w md os a ge m c Test Honest Env Built Unique
    (fun y Y => SelectFamilies.origin_address md os a Built y "c" Y (or_introl eq_refl))
    x l p u inner Site Cut Reach (conj Get _) Now Path Bank).
  intros n remote Name Copy Object rep last Reached. destruct remote.
  - rewrite Name in Remote. apply andb_true_iff in Remote as [Import Bind].
    exact (imported n rep last Test Code Policy Supply Bind Import Copy Reached).
  - apply Local; [exact (Object eq_refl)|]. intros dst t Label Bound. unfold stays. rewrite Policy.
    rewrite <- Code in Label,Bound,Visible.
    exact (ImageGet.here files locate units relocate i n dst false t Visible Linked Label Bound).
Qed.
End Image.
