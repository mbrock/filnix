(** A callee first unpacks its arguments and then runs its compiled body.
    The machine can stop at either stage. We follow each instruction
    until a call leaves the file or the callee returns to its caller. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Syntax Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectImport SelectCrossEdge FunctionImage FileCuts ImageViews SelectFile Located OpenLocated SelectTrack SelectDriver SelectRouting.
From Backend Require LinkedIR ImagePolicy SelectRun ImageRoutes ImageOpcode PacketRoot Ledger NextChoice.
From Backend Require ProviderCursor BufferEntry.
From Backend Require PacketManifest PacketAccess.
Import ListNotations.
Local Open Scope string_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Driver.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (Term.name * id).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let E := LinkedIR.E_link_roots extra L.
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Let pol := PacketManifest.policy (extra:=extra) raw units V providers locate relocate i D.
Hypothesis Linked : image_linked files locate units relocate.
Variable services : services_at files locate V i.
Definition mode := ImageRun (addr A) pol (fun x => locate x = None)
  (PacketManifest.extends (extra:=extra) raw units V providers locate relocate i D)
  (ImageOpcode.ordinary files locate relocate i)
  (ImageRoutes.runtime files locate units relocate V i Linked services).
From Backend Require ReturnCut SelectReturn ProviderDelivery.
Variable c : function_call.
(** A variadic adapter must return its result through the packet. A fixed
    body can use its ordinary return registers. *)
From Backend Require BufferedOrigin SharedExit.
Definition result := SharedExit.at_label (extra:=extra) raw V providers i D c.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result (env A) (layout_of (program A)).
Lemma leaves p x u accept : SelectRun.request pol c p x u accept ->
  exists j q, foreign files locate relocate i x u = Some (j,q) /\ pushable files i p u.
Proof.
  intros [Ask|[(j & q & n & m & b & _ & Hit & Room & _)|[-> (site & sig & j & b & xs & m & F & thread & H & q & r & _ & _ & Offer & _ & _ & _ & (_ & _ & Hit & Room & _) & _)]]].
  - destruct Ask as [name j q site b xs m F thread H t Over Push Direct Offer|n j q t receive Visit].
    + exists j,q. split; [|exact Push]. exact (ImageRoutes.redirect files locate units relocate i Linked (ins0 "call" [sym name]) t name j q eq_refl Over).
    + destruct Visit as (_ & _ & Hit & _ & Room & _). exists j,q. now split.
  - exists j,q. now split.
  - exists j,q. now split.
Qed.
From Backend Require ImageHistory UniqueCheck ProviderDriver.
Local Abbreviation ask := (SelectRun.request pol).
Let extend := PacketManifest.extends (extra:=extra) raw units V providers locate relocate i D.
Definition body := ProviderDriver.body (extra:=extra) files locate units relocate V L i ask extend Linked services c result.
Definition cursor := ProviderDriver.cursor (extra:=extra) files locate units relocate V L i ask extend Linked services c result.
Definition enter := ProviderDriver.enter (extra:=extra) files locate units relocate V L i ask extend Linked services c result.
Definition label := ProviderDriver.label (extra:=extra) files locate units relocate V L i ask extend Linked services c result.
Definition inside := ProviderDriver.inside (extra:=extra) files locate units relocate V L i ask extend Linked services c result leaves.
Definition audit := ProviderDriver.audit (extra:=extra) files locate units relocate V L i ask extend Linked services c result leaves.
(** A cross-file step suspends the caller. A matching receipt and the
    history of the return let us resume at the following line. *)
Lemma choose p u op suf args h j q v : cursor p u -> nth_error (code A) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  exists accept, SelectRun.request pol c p (Ins op suf args) u accept /\
    forall t, accept t -> ImageHistory.replay files locate relocate i p u i (S p) t -> cursor (S p) t.
Proof.
  intros H At Push. pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Push)) as Away.
  assert (NotLocal : ~ stays mode (Ins op suf args) u).
  { change (ImagePolicy.leaves files locate relocate i (Ins op suf args) u <> false).
    unfold ImagePolicy.leaves. rewrite Away. discriminate. }
  inversion H as [p0 u0 Body|p0 u0 op' suf' args' y Here Local]; subst.
  2: { unfold y in *. fold A in Here. rewrite At in Here. injection Here as <- <- <-. contradiction. }
  destruct Body as (Prefix & cut & rep & l & Restart & Path & Tree).
  change (SelectRun.tree (addr A) E pol BufferEntry.owned result (env A) (layout_of (program A)) c cut rep false l p u) in Tree.
  inversion Tree as [|l0 m0 p0 u0 name Here Move Tail|l0 p0 u0 op' suf' args' y Here Access Local Next Halted Progress|
    l0 p0 u0 op' suf' args' accept y Here Access Leave Ask Resume]; subst; fold A in Here; [congruence| |].
  - unfold y in *. rewrite At in Here. injection Here as <- <- <-. exact (False_rect _ (NotLocal Local)).
  - unfold y in *. rewrite At in Here. injection Here as <- <- <-. exists accept. split; [exact Ask|].
    intros t Answer Replay. destruct Prefix as (log & Past & Depth).
    pose proof (Replay _ _ _ _ Past Depth) as P. destruct (Resume t Answer P) as (m' & Move & Tail).
    apply ProviderCursor.handoff. split; [exact P|]. exists cut,rep,m'. split; [exact Restart|].
    split; [eapply extend_run; eassumption|now apply Restart].
Qed.
Lemma move p u op suf args h q v : cursor p u -> nth_error (code A) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next i q None,v) -> cursor q v.
Proof.
  intros Current At Step. unfold step in Step. destruct (foreign _ _ _ _ _ _) as [[j r]|] eqn:F.
  { destruct (enter_local _ _ _ _) as [[[|] t]|]; discriminate. }
  destruct (file_step _ _ _ _ _) as [[[r|why] t]|] eqn:X; try discriminate.
  - inversion Step; subst. exact (inside p u op suf args h (Go q) v Current At F X).
  - destruct why as [[x| |]| | | | |x]; try discriminate; destruct (locate x) as [[j r]|]; discriminate.
Qed.
Lemma returning x v o t : result c (Returned x) v o t -> x = SelectReturn.caller_pc (call_machine c).
Proof.
  unfold result,SharedExit.at_label. destruct (BufferedOrigin.fixed_buffer c).
  { intros (post & [(fr & fuel & ir & K & ro & arrays & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pc & _) _] & _). exact Pc. }
  destruct (PacketRoot.adapter c) eqn:Adapter.
  - unfold ProviderDelivery.result,PacketRoot.result. rewrite Adapter.
    intros [[(fr & fuel & ir & K & ro & arrays & _ & _ & _ & _ & _ & _ & _ & _ & Pc & _) _] _]. exact Pc.
  - intros (ls & [Base _] & _). exact (proj1 (proj2 Base)).
Qed.
Lemma exiting p u op suf args h action v : cursor p u -> nth_error (code A) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (action,v) ->
  let k := SelectReturn.caller_pc (call_machine c) in let report := exists o t, result c (Returned k) v o t in
  match action with
  | done (Procedure (Returned x)) => x = k /\ locate x = None /\ report
  | next j q (Some (back _ _ _ _)) => locate k = Some (j,q) /\ report
  | _ => True end.
Proof.
  intros Current At Step. unfold step in Step. destruct (foreign _ _ _ _ _ _) as [[j r]|] eqn:F.
  { destruct (enter_local _ _ _ _) as [[[|] t]|]; inversion Step; auto. }
  destruct (file_step _ _ _ _ _) as [[[r|[[x| |]| | | | |x]] t]|] eqn:X; try (inversion Step; exact I).
  2: { destruct (locate x); inversion Step; exact I. }
  destruct (inside p u op suf args h (Halt (Procedure (Returned x))) t Current At F X) as (o & last & Done).
  pose proof (returning x t o last Done) as Pc. subst x.
  destruct (locate _) as [[j q]|] eqn:Hit; inversion Step; subst; cbn zeta; eauto.
Qed.
End Driver.
End PrivateRoots.
