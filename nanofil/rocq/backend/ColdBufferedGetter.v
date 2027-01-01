(** A buffered caller can load a relocated table on its private
    stack. The caller's path reaches the same memory whose roots
    survive the getter, even if earlier calls changed that memory. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Amd64Compiled Amd64AuditCompiler Located Gimso SelectTerms SelectCrossEdge FunctionImage
  ImageViews SelectRep SelectDriver SelectInv SelectRouting DirectGetter OpenLocated.
From Backend Require BufferedGetterRow BufferedCross BufferedOrigin BufferedItems BufferedGetRun
  BufferedLocalGetterRow SelectFamilies SelectRun ImageGet DirectManifest NextChoice JointInvariant
  JointPolicy ColdLinked ColdChosen ColdRequest ColdAlternative ColdCarry ColdFixedGetter ColdEntryHistory ColdFixedHistory
  JointGetter Frozen ImageEnvironment SendCut SelectGetterRoots PacketTransfer.
Local Open Scope string_scope.
Section Image.
Context {extra : list Values.ptr} {count:nat} {pointer : JointInvariant.test count}.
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
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let provide := ColdAlternative.provided files locate relocate V T data hs s frames gs.
Let plain := DirectGetter.provided files locate relocate V.
Let loader := Some (ColdRequest.Snapshot T data hs s frames gs).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable evidence : @SendCut.evidence count.
Variable i : id.
Variable D : SelectRuntime.footprint.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Let policy := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs i D pointer evidence.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let mode := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how policy Linked (Services i).
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable m : routing a.
Theorem row :
  JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how ->
  FunctionImage.built A -> SelectRuntime.honest w (rt A) -> BufferedOrigin.buffered c = true -> BufferedOrigin.laws w md c ->
  force_pieces (module_code_allocated md) = Some os -> policy_of m = policy_of mode ->
  BufferedItems.row E w md os a ge m how c (fun x => accepts (provide i) os md x = true /\
    supply files locate relocate V i D (BufferedOrigin.lender c) (plain i) /\
    ColdEntryHistory.carries (extra:=extra) raw locate relocate V providers T data hs s frames gs i how c).
Proof.
  intros Entry (_ & _ & (out & Build & Code & Unique) & Env) Honest Test Laws Built Policy
    x l p u inner Site Cut Reach Start Now Path Bank [Check [Supply All]].
  pose proof (ColdFixedHistory.history (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs i D how c All) as History.
  pose proof Now as [Sender _ _ _ _ _ _ _ _ _ _ _ _].
  change (force_pieces (module_code_allocated md) = Some out) in Build.
  rewrite Built in Build. injection Build as <-. rewrite Code in Unique.
  unfold accepts in Check. rewrite !andb_true_iff in Check. destruct Check as [[Get Visible] Remote].
  refine (BufferedGetRun.row w md os a ge m c how Test Honest Env Built Unique
    (fun y Y => SelectFamilies.origin_address md os a Built y "c" Y (or_introl eq_refl))
    x l p u inner Site Cut Reach Start Now Path Bank (conj Get _)).
  intros n remote Name Copy Object rep l0 Here. destruct remote.
  2: { apply BufferedLocalGetterRow.local; [exact (Object eq_refl)|]. intros dst t Label Bound. unfold stays. rewrite Policy.
    rewrite <- Code in Label,Bound,Visible.
    exact (ImageGet.here files locate units relocate i n dst false t Visible Linked Label Bound). }
  rewrite Name in Remote. apply andb_true_iff in Remote as [Import Bind].
  refine (BufferedGetterRow.at_import raw V providers i D c os a m n rep l0 Laws Code _ _ Import Copy).
  { unfold provide,ColdAlternative.provided in Bind. apply orb_true_iff in Bind as [Lib|Alt];
      [now apply andb_true_iff in Lib as [Agree _]|now apply andb_true_iff in Alt as [Agree _]]. }
  intros pc v K ro arr line Environment H B Kind Missing Function At Size Prefix Away Room State Roots Keep.
  change (SelectRun.prefix (policy_of m) c pc v) in Prefix. rewrite Policy in Prefix. fold owner files A md ge w in Away |- *. rewrite Policy in Away |- *.
  destruct (plain i n) eqn:Old.
  - destruct (BufferedCross.remote_chosen (extra:=extra) (pointer:=pointer) (loader:=loader) raw locate units relocate V providers start first i D true evidence c how (plain i) n pc v l0 K ro arr
      Linked (Services i) (JointGetter.give_chosen (extra:=extra) (loader:=loader) raw units V providers locate relocate start first true evidence)
      H Environment B Sender Supply Old Kind Missing Function At Size Away Room State Roots Keep) as (accept & Ask & Resume).
    exists accept. split; [|exact Resume].
    exact (ColdChosen.previous (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs i D pointer evidence how c pc line v accept Ask).
  - assert (Trace : ColdCarry.path extra raw V providers i how c l0).
    { pose proof (ColdCarry.ordinary extra raw V providers i c l0 Here) as Run.
      destruct how as [|ys words]; [exact Run|].
      destruct Sender as [_ (_ & site & args & (_ & Nonvar & _) & -> & _)].
      destruct Run as (ini & (fr & seed & z & Neg & Init & Load & Eq) & Walk).
      exists ini. split; [|exact Walk]. exists fr,seed,z. split; [exact Neg|]. split; [|now split].
      cbn [BufferedOrigin.entry_frame] in Init |- *. unfold call_frame,packet_frame in *. now rewrite Nonvar in Init |- *. }
    assert (Physical : BufferedOrigin.lender c = PacketTransfer.physical c) by (unfold BufferedOrigin.lender; now rewrite Test).
    rewrite <- Physical in Keep |- *.
    exists (SelectGetterRoots.getter_return w md ge (BufferedOrigin.lender c) n v l0 K ro). split; [|auto].
    exact (ColdFixedGetter.send (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs i D pointer evidence
      how c pc v n l0 K ro arr History Entry Prefix Environment H Old Bind Kind Missing At Size Away Trace Room State Roots Keep).
Qed.
End Image.
