(** The ordinary caller uses the original provider when it can. Otherwise the loader must establish the table history for this particular call. *)
From Backend Require ColdGetterVisit ColdChosen.
From Backend Require ColdFixedHistory.
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64AuditDecode Amd64Checks Amd64Labels Located Gimso SelectTerms
  SelectCrossEdge FunctionImage ImageViews SelectRep SelectDriver SelectInv SelectRouting
  SelectGetterForm SelectGetterRun.
From Backend Require Ownership ImageGet ImagePolicy SelectRuntime SelectFamilies SelectRun DirectPolicy DirectProvider ImageGetterRow LinkedIR.
From Backend Require Import DirectGetter.
From Backend Require JointFamilies JointInvariant JointPolicy BufferedOrigin BufferedEvent NextChoice DirectManifest.
Import ListNotations.
From Backend Require Import SelectTrack OpenLocated. From Backend Require ColdFixedGetter ColdFixedRun ColdRows ColdCrossing ColdLinked ColdPolicy ColdCarry ColdAlternative ColdRequest ImageEnvironment Frozen RemoteActual SharedExit Joint LibraryOffer Lift ReturnCut FixedGetter GetterVisit.
Section Image.
Context {extra : list Values.ptr} {count:nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let ptr := JointFamilies.ptr arms.
Let shared := SharedExit.at_label (extra:=extra) raw V providers.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let E := ColdLinked.framed extra L.
Let actual := ColdCrossing.actual (extra:=extra) raw locate relocate V providers.
Let policy i D := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Local Open Scope string_scope.
Let plain := DirectGetter.provided files locate relocate V.
Let provide := ColdAlternative.provided files locate relocate V T data hs storage frames gs.
Theorem getter (Good : forall i, built (files i))
    (Supply : Joint.Supply_with (extra:=extra) (loader:=loader) raw units V providers locate relocate library plain marks start first) :
  ColdRows.getter (extra:=extra) (arms:=arms) raw locate units relocate V providers provide start first T data hs storage frames gs Linked Services.
Proof.
  intros i D c os A md ge w Entry Ready Built a m Eq Policy x l pc u Site Cut Reach [[Trace Inv] [_ Actual]] [Test All].
  change (policy_of m = policy_of (JointPolicy.mode (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary (policy i D) Linked (Services i))) in Policy.
  pose proof Entry as (Called & _ & Source & Honest & _ & _ & Framed & _).
  pose proof (Good i) as (Valid & _ & (out & Build & Code & Unique) & Env).
  change (force_pieces (Regs.module_code_allocated md) = Some out) in Build. change (code A = output_lines out) in Code. change (unique_labels (code A) = true) in Unique. rewrite Built in Build. injection Build as <-. rewrite Code in Unique.
  set (result := ReturnCut.result_by (ir_runs E) w ge).
  refine (track_by a m ge (fun _ => True) _ _ _ _ _ _ result result (fun _ _ _ _ _ h => h)
    (Lift.from_memory (extra:=extra) m E _ result ge (layout_of md) _ os md (inv_by w md os a ge true m) c l pc u w L (lc_mem l) _ Trace) I Actual).
  destruct (accepts (plain i) os md x) eqn:Old.
  { pose proof (proj1 (Supply i D c _ Called Framed (proj1 Source))) as Provide.
    unfold BufferedOrigin.lender in Provide. rewrite (BufferedEvent.fixed _ _ _ Ready) in Provide.
    refine (FixedGetter.run (E:=E) (result:=result) files locate units relocate V i D (plain i) os a m c x l pc u Linked (Services i)
      Valid Built Code Unique Env Honest Ready (f_equal SelectRun.leaves Policy) _ Provide Old Site Cut Reach Inv).
    intros p n j q v accept (Check & Kind & Hit & Route & Room & Align & Limit & Low & Range & [mem Memory] & Contract & Ask).
    refine (eq_ind_r (fun pol => SelectRun.request pol c p (ins0 "call" [plt (DirectProvider.sym_of n)]) v accept) _ Policy). left. right. exists j,q. split; [exact Hit|]. split; [exact Room|]. left. split.
    - split; [left; right; left; eexists; reflexivity|]. split; [|intros [Bad|Bad]; discriminate]. intros y _ k _. right. exists n,mem.
      unfold BufferedOrigin.lender. rewrite (BufferedEvent.fixed _ _ _ Ready).
      exact (conj eq_refl (conj Check (conj Kind (conj Route (conj Memory (conj Limit (conj Low (conj Range Contract)))))))).
    - exact (ColdGetterVisit.offer_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first actual i D c BufferedOrigin.ordinary j q p (ins0 "call" [plt (DirectProvider.sym_of n)]) v n accept Route eq_refl (or_introl Ask)). }
  unfold accepts in Test,Old. rewrite !andb_true_iff in Test. destruct Test as [[Get Visible] Remote].
  rewrite Get,Visible in Old.
  refine (ColdFixedRun.run_at w md os a ge m Honest Valid Built Unique Env
    (fun y Y => SelectFamilies.origin_address md os a Built y "c" Y (or_introl eq_refl)) _ c x l _ pc u Get Site Cut Reach Inv).
  - intros n dst remote t Label Bound. unfold stays. refine (eq_ind_r (fun pol => SelectRun.leaves pol (ins0 "call" [get_operand remote n]) t = false) _ Policy). rewrite <- Code in Label,Bound,Visible.
    exact (ImageGet.here files locate units relocate i n dst remote t Visible Linked Label Bound).
  - intros n Name Copy. rewrite Name in Remote,Old. apply andb_true_iff in Remote as [Import Bind].
    rewrite Import in Old. cbn [andb] in Old. split; [congruence|]. intros _. split.
    + intros b Row. assert (Agree : agrees (at_file V i) ge n = true).
      { unfold provide,ColdAlternative.provided in Bind. apply orb_true_iff in Bind as [Lib|B];
          [now apply andb_true_iff in Lib as [Lib _]|now apply andb_true_iff in B as [B _]]. }
      unfold agrees in Agree. change (SelectRuntime.function_lower (at_file V i) n = Some b) in Row. rewrite Row in Agree.
      destruct (SelectRuntime.imported_data _ _); [discriminate|].
      destruct (Term.lookup _ _) as [[v cap]|]; [|discriminate]. destruct cap; try discriminate.
      rewrite !andb_true_iff,Z.eqb_eq in Agree. destruct Agree as [[_ ->] NameEq].
      apply term_eqb_eq in NameEq. now subst.
    + intros p v K ro arr Prefix s line At Size Leaves Range Align Limit Low Sep Access State Roots Keep.
      rewrite Policy in Prefix,Leaves |- *.
      destruct (imported_copy md os n Valid Built Import) as [Kind Missing]. rewrite <- Code in At,Size,Missing.
      pose proof (ColdFixedGetter.send (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual
        BufferedOrigin.ordinary c p v n l K ro arr (ColdFixedHistory.history (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D BufferedOrigin.ordinary c All) Entry Prefix Env Honest Old Bind (Kind Copy) Missing At Size Leaves
        (ColdCarry.ordinary extra raw V providers i c l Actual) (conj Range (conj Align (conj Limit (conj Low (conj Sep Access))))) State Roots) as Send.
      unfold BufferedOrigin.lender in Send. rewrite (BufferedEvent.fixed _ _ _ Ready) in Send.
      eexists. split; [exact (Send Keep)|auto].
Qed.
End Image.
