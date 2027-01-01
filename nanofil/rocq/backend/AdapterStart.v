(** When the [[fast-generic-convention|adapter]] finishes copying arguments, its private body
    inherits the IR path from the original public entry. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended SelectRouting OpenLocated.
From Backend Require BufferedOrigin DirectManifest NextChoice Joint PacketRoot RootProvider JointFamilies JointInvariant
  JointPolicy ProviderCursor PacketDriver LinkedIR ImageOrigin ImagePolicy SendCut.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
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
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let E := LinkedIR.E_link_roots extra L.
Variable evidence : @SendCut.evidence count.
Let policy := JointInvariant.policy_by (extra:=extra) pointer raw locate units relocate V providers start first evidence i D.
Let mode := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary policy Linked (Services i).

(** The helper borrows no incoming stack slots. Erasing the arguments
    preserves the entry label and the machine that reaches the helper. *)
Lemma loans (test : PacketRoot.adapter c = true) :
  ImagePolicy.selected_sites files locate relocate w i (BufferedOrigin.lender c) ->
  sites_for_by (fun p u => SelectRouting.needs (code:=code A) w p /\ reaches mode c p u /\
    forall line, nth_error (code A) p = Some line -> stays mode line u)
    (fun x => locate x = None) w (program A) (ImageOrigin.lender c) (addr A).
Proof.
  unfold BufferedOrigin.lender,BufferedOrigin.buffered. rewrite test. cbn [orb].
  fold (PacketTransfer.physical c). replace (PacketTransfer.physical c) with (ImageOrigin.lender c)
    by (unfold ImageOrigin.lender; now rewrite test).
  intros Sites p l n u m H Built Out (Need & (log & Run & Depth) & Stay).
  exact (Sites p l n u m H Built Out (conj Need (conj (ex_intro _ log
    (conj (reach_lender files locate relocate i c log i p u Run) Depth)) Stay))).
Qed.

(** The adapter can stop before it calls the body. On the other path,
    the first body state supplies the initial [[frame]] for the IR run. *)
Lemma cursor p (test : PacketRoot.adapter c = true) :
  RootProvider.selected E w (program A) (rt A) (env A) c test p (code A) (addr A) mode ->
  JointInvariant.cur_by (extra:=extra) pointer raw locate units relocate V providers start first Linked Services evidence
    (SharedExit.at_label (extra:=extra) raw V providers i D c) i D c BufferedOrigin.ordinary p (call_machine c).
Proof.
  intro Selected. destruct (RootProvider.handoff _ _ _ _ _ _ _ _ _ _ _ Selected) as (cut & rep & Restart & Begin).
  refine (JointPolicy.enter (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary
    policy Linked (Services i) c
    (fun _ => BufferEntry.owned) (fun _ => PacketDriver.result (extra:=extra) raw V providers i D c)
    (JointInvariant.initial raw V providers i c) cut rep p (call_machine c) _ _);
    unfold PacketDriver.result,SharedExit.at_label,BufferedOrigin.fixed_buffer; rewrite test,Bool.andb_false_r; [exact Restart|].
  clear Selected. revert Begin. generalize (call_machine c). revert p. fix IH 3. intros p u H.
  destruct H as [p u [Reach [l [(fuel & init & s & Neg & (fr & st & Frame & Load & _ & Eq) & Path) Tree]]]|p u op suf args x Here Stay Access Step].
  - apply ProviderCursor.handoff. split; [exact Reach|]. exists l. split; [|exact Tree].
    exists s. split; [|exact Path]. exists fr,st,fuel. split; [exact Neg|]. split; [exact Frame|]. now split.
  - eapply ProviderCursor.local; [exact Here|exact Stay|exact Access|].
    intro h. destruct (Step h) as [(q & v & Go & More)|Stop]; [|now right].
    left. exists q,v. split; [exact Go|exact (IH q v More)].
Qed.
End Image.
End PrivateRoots.
