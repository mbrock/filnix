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
From Backend Require PacketDriver BufferedOrigin ReturnCut SelectReturn ProviderDelivery ImageHistory UniqueCheck.
Import ListNotations.
Local Open Scope string_scope.

Section PrivateRoots.
Context {private : list Values.ptr}.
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
Let E := LinkedIR.E_link_roots private L.
Variable i : id.
Variable D : footprint.
Let A := files i.
Let w := active_world V i D.
Definition local_answer p l u (accept : machine -> Prop) := exists service,
  foreign files locate relocate i l u = None /\ outside_call files locate relocate i l = Some service /\
  forall h, let run := file_step (addr A) h p (FunctionImage.routed_line files locate relocate i l) u in
    (exists v, run = Some (Go (S p),v) /\ accept v) \/
    (exists why, run = Some (Halt (RuntimeStop service why),u) /\
      SelectFile.runtime_exception (RuntimeStop service why) u).
Variable how : BufferedOrigin.binding.
Definition arm := BufferedOrigin.binding -> function_call -> nat -> line -> machine -> (machine -> Prop) -> Prop.
Record policy := Policy {
  legacy : arm;
  extra : arm;
  offer : id -> nat -> arm;
  offered : forall b c p l u accept, extra b c p l u accept <->
    exists j q, foreign files locate relocate i l u = Some (j,q) /\ pushable files i p u /\ offer j q b c p l u accept
}.
Variable R : policy.
Definition old c p l u accept := legacy R how c p l u accept /\ PacketManifest.request (extra:=private) raw units V providers locate relocate i D c p l u accept.
Definition prior c p l u accept := old c p l u accept \/ extra R how c p l u accept.
Definition request c p l u accept := prior c p l u accept \/ local_answer p l u accept.
Definition pol := SelectRun.Policy (ImagePolicy.prefix files locate relocate i)
  (ImagePolicy.leaves files locate relocate i) request (fun _ _ => True).
Hypothesis Linked : image_linked files locate units relocate.
Lemma leaves c p l u accept : prior c p l u accept ->
  exists j q, foreign files locate relocate i l u = Some (j,q) /\ pushable files i p u.
Proof.
  intros [[_ Remote]|More]; [exact (PacketDriver.leaves (extra:=private) raw locate units relocate V providers i D Linked c p l u accept Remote)|].
  apply (offered R) in More as (j & q & F & P & _). now exists j,q.
Qed.
Variable services : services_at files locate V i.
Definition mode := ImageRun (addr A) pol (fun x => locate x = None)
  (PacketManifest.extends (extra:=private) raw units V providers locate relocate i D)
  (ImageOpcode.ordinary files locate relocate i)
  (ImageRoutes.runtime files locate units relocate V i Linked services).
Variable c : function_call.
Variable owner_at : BufferedOrigin.binding -> function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop.
Variable result_at : BufferedOrigin.binding -> function_call -> procedure_exit -> machine -> Semantics.outcome -> Memory.mem -> Prop.
Variable initial_at : BufferedOrigin.binding -> lconfig -> Prop.
Let own := owner_at how.
Let result := result_at how.
Definition path l := exists first, initial_at how first /\ open_lreachable E (env A) (layout_of (program A)) first l.
Lemma advance l m : path l -> open_lreachable E (env A) (layout_of (program A)) l m -> path m.
Proof. intros (s & Init & Run) Step. exists s. split; [exact Init|eapply Relation_Operators.rt_trans; eassumption]. Qed.
Let run := run_by mode (OutsideStep:=E) own result (env A) (layout_of (program A)).
Definition body p u := reaches mode c p u /\ exists cut rep l,
  (forall l p u, reaches mode c p u -> run cut rep c (cut p) l p u -> run cut rep c false l p u) /\
  path l /\ run cut rep c false l p u.
Definition cursor := ProviderCursor.cursor (addr A) mode c body.

(** The promotion helper can change the machine state. We choose the
    matching IR state only when the adapter hands control to the body.
    If the body starts at a loop header, the restart proof supplies
    the next instruction there. *)
Lemma enter cut rep p u :
  (forall l q v, reaches mode c q v -> run cut rep c (cut q) l q v -> run cut rep c false l q v) ->
  ProviderCursor.cursor (addr A) mode c (fun q v => reaches mode c q v /\
    exists l, path l /\ run cut rep c (cut q) l q v) p u -> cursor p u.
Proof.
  intro Restart. revert p u. fix IH 3. intros p u H.
  destruct H as [p u [Reach [l [Path Tree]]]|p u op suf args x Here Stay Access Step].
  - apply ProviderCursor.handoff. split; [exact Reach|]. exists cut,rep,l.
    split; [exact Restart|]. split; [exact Path|now apply Restart].
  - eapply ProviderCursor.local; [exact Here|exact Stay|exact Access|].
    intro h. destruct (Step h) as [(q & v & Go & More)|Stop]; [|now right].
    left. exists q,v. split; [exact Go|exact (IH q v More)].
Qed.
Definition verdict why v := match why with
  | Procedure (Returned k) => exists o last, result c (Returned k) v o last
  | _ => True end.
Let extend := PacketManifest.extends (extra:=private) raw units V providers locate relocate i D.
Lemma label p u n : cursor p u -> nth_error (code A) p = Some (Label (LSym n)) -> cursor (S p) u.
Proof.
  intros H At. inversion H as [p0 u0 Body|p0 u0 op suf args x Here]; subst; [|rewrite At in Here; discriminate].
  destruct Body as (Prefix & cut & rep & l & Restart & Path & Tree).
  change (SelectRun.tree (addr A) E pol own result (env A) (layout_of (program A)) c cut rep false l p u) in Tree.
  inversion Tree as [|l0 m p0 u0 name Here Move Tail| |]; subst; [|rewrite At in *; discriminate|rewrite At in *; discriminate].
  pose proof (proj1 (proj2 extend) _ _ _ _ Prefix At) as Next.
  apply ProviderCursor.handoff. split; [exact Next|]. exists cut,rep,m. split; [exact Restart|]. split; [|now apply Restart].
  eapply advance; [exact Path|now apply lift_run].
Qed.
Import FunctionImage.
Lemma inside p u op suf args h act v : let x := Ins op suf args in
  cursor p u -> nth_error (code A) p = Some x -> foreign files locate relocate i x u = None ->
  file_step (addr A) h p (routed_line files locate relocate i x) u = Some (act,v) ->
  match act with Go q => cursor q v | Halt why => verdict why v end.
Proof.
  intros x H At Away Step. inversion H as [p0 u0 Body|p0 u0 op' suf' args' y Here Local Access More]; subst.
  2: { rewrite At in Here. assert (Eq : x = y) by congruence. rewrite <- Eq in Local,More.
       change (ImagePolicy.leaves files locate relocate i x u = false) in Local.
       unfold ImagePolicy.leaves in Local. rewrite Away in Local. unfold routed_line in Step.
       destruct (outside_call files locate relocate i x); [discriminate|].
       destruct (More h) as [(q & t & Go & Tail)|(name & t & Stop)]; rewrite Step in *;
         [injection Go as -> ->; assumption|injection Stop as -> ->; exact I]. }
  destruct Body as (Prefix & cut & rep & l & Restart & Path & Tree).
  change (SelectRun.tree (addr A) E pol own result (env A) (layout_of (program A)) c cut rep false l p u) in Tree.
  inversion Tree as [| |l0 p0 u0 op' suf' args' y Here Access Local Next Halted Progress|
    l0 p0 u0 op' suf' args' accept y Here Access Leave Ask Resume]; subst; [rewrite At in *; discriminate| |].
  - unfold x,y in *. rewrite At in Here. injection Here as <- <- <-.
    change (ImagePolicy.leaves files locate relocate i (Ins op suf args) u = false) in Local.
    pose proof Local as Stay. unfold ImagePolicy.leaves in Stay. rewrite Away in Stay.
    unfold routed_line in Step. destruct (outside_call files locate relocate i (Ins op suf args)); [discriminate|].
    destruct act as [q|why].
    + pose proof (proj2 (proj2 extend) c p u op suf args h q v Prefix At Local Step) as P.
      destruct (Next h q v I Step) as (m & Move & Tail). apply ProviderCursor.handoff.
      split; [exact P|]. exists cut,rep,m. split; [exact Restart|].
      split; [eapply advance; eassumption|now apply Restart].
    + specialize (Halted h why v I Step). destruct why as [[k| |]| | | | |]; try exact I.
      destruct Halted as (last & o & _ & _ & _ & Done). now exists o,(lc_mem last).
  - unfold x,y in *. rewrite At in Here. injection Here as <- <- <-.
    destruct Ask as [Remote|(service & _ & _ & Answer)].
    { destruct (leaves c _ _ _ _ Remote)
        as (j & q & Hit & _). discriminate (eq_trans (eq_sym Hit) Away). }
    destruct (Answer h) as [(t & Go & Reply)|(why & Halted & _)].
    2: { rewrite Step in Halted. injection Halted as -> ->. exact I. }
    rewrite Step in Go. injection Go as -> ->.
    assert (P : ImagePolicy.prefix files locate relocate i c (S p) t).
    { destruct Prefix as (log & Past & Depth). exists log. split; [|exact Depth].
      refine (execute files locate relocate i c log i p u op suf args h i (S p) None t Past At _).
      unfold step. rewrite Away. fold A. rewrite Step. reflexivity. }
    destruct (Resume t Reply P) as (m & Move & Tail). apply ProviderCursor.handoff.
    split; [exact P|]. exists cut,rep,m. split; [exact Restart|].
    split; [eapply advance; eassumption|now apply Restart].
Qed.
(** A cross-file step suspends the caller. A matching receipt and the
    history of the return let us resume at the following line. *)
Lemma choose p u op suf args h j q v : cursor p u -> nth_error (code A) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  exists accept, (old c p (Ins op suf args) u accept \/ offer R j q how c p (Ins op suf args) u accept) /\
    forall t, accept t -> ImageHistory.replay files locate relocate i p u i (S p) t -> cursor (S p) t.
Proof.
  intros H At Push. pose proof (proj1 (UniqueCheck.away files locate relocate i _ _ _ _ _ _ _ Push)) as Away.
  assert (NotLocal : ~ stays mode (Ins op suf args) u).
  { change (ImagePolicy.leaves files locate relocate i (Ins op suf args) u <> false).
    unfold ImagePolicy.leaves. rewrite Away. discriminate. }
  inversion H as [p0 u0 Body|p0 u0 op' suf' args' y Here Local]; subst.
  2: { unfold y in *. rewrite At in Here. injection Here as <- <- <-. contradiction. }
  destruct Body as (Prefix & cut & rep & l & Restart & Path & Tree).
  change (SelectRun.tree (addr A) E pol own result (env A) (layout_of (program A)) c cut rep false l p u) in Tree.
  inversion Tree as [|l0 m0 p0 u0 name Here Move Tail|l0 p0 u0 op' suf' args' y Here Access Local Next Halted Progress|
    l0 p0 u0 op' suf' args' accept y Here Access Leave Ask Resume]; subst; fold A in Here; [congruence| |].
  - unfold y in *. rewrite At in Here. injection Here as <- <- <-. exact (False_rect _ (NotLocal Local)).
  - unfold y in *. rewrite At in Here. injection Here as <- <- <-.
    destruct Ask as [Ask|(service & No & _)]; [|rewrite Away in No; discriminate].
    exists accept. split.
    { destruct Ask as [Old|More]; [now left|].
      apply (offered R) in More as (dst & pc & F & _ & Offer).
      rewrite Away in F. injection F as <- <-. now right. }
    intros t Answer Replay. destruct Prefix as (log & Past & Depth).
    pose proof (Replay _ _ _ _ Past Depth) as P. destruct (Resume t Answer P) as (m' & Move & Tail).
    apply ProviderCursor.handoff. split; [exact P|]. exists cut,rep,m'. split; [exact Restart|].
    split; [eapply advance; eassumption|now apply Restart].
Qed.
Lemma ordinary p u x : stays mode x u ->
  (forall h, exists act v, file_step (addr A) h p x u = Some (act,v) /\
     match act with Halt (Escaped _) => False | _ => True end) ->
  forall h, exists a v, step files locate relocate i p h x u = Some (a,v).
Proof.
  intros Local Progress h. change (ImagePolicy.leaves files locate relocate i x u = false) in Local.
  unfold ImagePolicy.leaves in Local. destruct (foreign files locate relocate i x u) eqn:F; [discriminate|].
  destruct (outside_call files locate relocate i x) eqn:O; [discriminate|].
  unfold step,routed_line. rewrite F,O. fold A. destruct (Progress h) as ([j|why] & v & Step & Inside); rewrite Step.
  - eexists. eexists. reflexivity.
  - destruct why as [[k| |]| | | | |]; try (eexists; eexists; reflexivity); [|contradiction Inside].
    destruct (locate k) as [[j q]|]; eexists; eexists; reflexivity.
Qed.
(** The adapter uses the entry frame to justify its accesses. Once the
    body starts, we use the IR state reached by the compiled prefix. *)
Hypothesis Check : forall p u l, path l ->
  (forall op suf args, nth_error (code A) p = Some (Ins op suf args) ->
    permitted own (addr A) (layout_of (program A)) c l u (Ins op suf args)) ->
  recognised (code A) p /\ exists ir, BufferedOrigin.reaches_from how E (env A) c ir /\ forall access,
    amd64_attempts (addr A) p u access -> owns BufferEntry.owned (rt A) (code A) c ir u access \/ capability_permits ir access.
Lemma audit p u : built A -> In (IFunc (call_function c)) (program A) ->
  (exists fr, BufferedOrigin.entry_frame how (call_function c) (call_arguments c) = Some fr) -> cursor p u ->
  recognised (code A) p /\ progress files locate relocate i p u /\
  exists ir, BufferedOrigin.reaches_from how E (env A) c ir /\ forall access, amd64_attempts (addr A) p u access ->
    owns BufferEntry.owned (rt A) (code A) c ir u access \/ capability_permits ir access.
Proof.
  intros (Valid & Covered & _ & Env) Member [fr Frame] H.
  inversion H as [p0 u0 Body|p0 u0 op suf args x Here Local Access More]; subst.
  2: { destruct Access as (o & Decode & Permit). unfold x in *.
       split; [intros op' suf' args' At; rewrite Here in At; injection At as <- <- <-; now exists o|].
       split.
       - intros op' suf' args' At. fold A in At. rewrite Here in At. injection At as <- <- <-.
         apply ordinary; [exact Local|]. intro h. destruct (More h) as [(q & v & Go & _)|(name & v & Stop)];
           do 2 eexists; (split; [eassumption|exact I]).
       - exists (mkConfig fr [] (call_memory c) (-1)%Z). split.
         + exists fr,(-1)%Z. split; [exact Frame|apply Relation_Operators.rt_refl].
         + intros [a n r] (op' & suf' & args' & effect & At & Dec & Touch).
           rewrite Here in At. injection At as <- <- <-. rewrite Decode in Dec. injection Dec as <-.
           left. destruct (Permit a n r Touch) as [Loan|[File|[Singleton|[Mark|Object]]]];
             [now left|right; now left|right; right; now left|right; right; right; now left|right; right; right; right; now left]. }
  destruct Body as (Prefix & cut & rep & l & Restart & Path & Tree).
  change (SelectRun.tree (addr A) E pol own result (env A) (layout_of (program A)) c cut rep false l p u) in Tree.
  inversion Tree as [|l0 m p0 u0 name Here Move Tail|l0 p0 u0 op suf args x Here Access Local Next Halted Progress|
    l0 p0 u0 op suf args accept x Here Access Leave Ask Resume]; subst; fold A in Here.
  - destruct (Check p u l Path) as [Rec Safe]; [intros; congruence|].
    split; [exact Rec|]. split; [|exact Safe]. intros op suf args At. fold A in At. congruence.
  - unfold x in *. destruct (permission_at _ _ _ _ _ _ _ _ Access) as (last & Move & Permit).
    destruct (Check p u last) as [Rec Safe]; [eapply advance; [exact Path|now apply lift_run]|intros op' suf' args' At; rewrite Here in At; injection At as <- <- <-; exact Permit|].
    split; [exact Rec|]. split; [|exact Safe]. intros op' suf' args' At. fold A in At. rewrite Here in At. injection At as <- <- <-.
    apply ordinary; [exact Local|]. intro h. destruct (Progress h I) as (act & v & Step). exists act,v.
    split; [exact Step|]. destruct act as [q|why]; [exact I|]. specialize (Halted h why v I Step).
    destruct why; try exact I. exact Halted.
  - unfold x in *. destruct (Check p u l Path) as [Rec Safe]; [intros op' suf' args' At; rewrite Here in At; injection At as <- <- <-; exact Access|].
    split; [exact Rec|]. split; [|exact Safe]. intros op' suf' args' At h. fold A in At. rewrite Here in At. injection At as <- <- <-.
    destruct Ask as [Remote|(service & No & _ & Answer)].
    + destruct (leaves c _ _ _ _ Remote)
        as (j & q & Hit & Push). exact (ImagePolicy.push files locate relocate i p u j q _ Hit Push h).
    + unfold step. rewrite No. fold A. destruct (Answer h) as [(t & Go & _)|(why & Stop & _)];
        [rewrite Go|rewrite Stop]; eexists; eexists; reflexivity.
Qed.
Hypothesis returning : forall x v o t, result c (Returned x) v o t -> x = SelectReturn.caller_pc (call_machine c).
Lemma move p u op suf args h q v : cursor p u -> nth_error (code A) p = Some (Ins op suf args) ->
  step files locate relocate i p h (Ins op suf args) u = Some (next i q None,v) -> cursor q v.
Proof.
  intros Current At Step. unfold step in Step. destruct (foreign _ _ _ _ _ _) as [[j r]|] eqn:F.
  { destruct (enter_local _ _ _ _) as [[[|] t]|]; discriminate. }
  destruct (file_step _ _ _ _ _) as [[[r|why] t]|] eqn:X; try discriminate.
  - inversion Step; subst. exact (inside p u op suf args h (Go q) v Current At F X).
  - destruct why as [[x| |]| | | | |x]; try discriminate; destruct (locate x) as [[j r]|]; discriminate.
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
  destruct (file_step _ _ _ _ _) as [[[r|[[x| |]| | | | |]] t]|] eqn:X; try (inversion Step; exact I);
    [|destruct (locate _) as [[j r]|]; inversion Step; exact I].
  destruct (inside p u op suf args h (Halt (Procedure (Returned x))) t Current At F X) as (o & last & Done).
  pose proof (returning x t o last Done) as Pc. subst x.
  destruct (locate _) as [[j q]|] eqn:Hit; inversion Step; subst; cbn zeta; eauto.
Qed.
End Driver.
End PrivateRoots.
