(** An [[fast-generic-convention|adapter]] unpacks its arguments before
    the compiled body starts. We check the machine at both stages.
    Each request to leave the file must identify a destination and
    prove that the stack has room for the return address. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Syntax Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectImport SelectCrossEdge FunctionImage FileCuts ImageViews SelectFile Located OpenLocated SelectTrack SelectDriver SelectRouting.
From Backend Require LinkedIR ImagePolicy SelectRun ImageRoutes ImageOpcode PacketRoot Ledger NextChoice.
From Backend Require ProviderCursor BufferEntry.
From Backend Require PacketAccess.
Import ListNotations.
Local Open Scope string_scope.

Section Driver.
Context {extra : list Values.ptr}.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Let E := LinkedIR.E_link_roots extra L.
Variable i : id.
Let A := files i.
Variable request : function_call -> nat -> line -> machine -> (machine -> Prop) -> Prop.
Let pol := SelectRun.Policy (ImagePolicy.prefix files locate relocate i)
  (ImagePolicy.leaves files locate relocate i) request (fun _ _ => True).
Variable extend : SelectRun.extends_here (addr A) pol.
Hypothesis Linked : image_linked files locate units relocate.
Variable services : services_at files locate V i.
Definition mode := ImageRun (addr A) pol (fun x => locate x = None)
  extend
  (ImageOpcode.ordinary files locate relocate i)
  (ImageRoutes.runtime files locate units relocate V i Linked services).
Variable c : function_call.
Variable result : FileCall.exit_contract.
Hypothesis leaves : forall p x u accept, request c p x u accept ->
  exists j q, foreign files locate relocate i x u = Some (j,q) /\ pushable files i p u.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result (env A) (layout_of (program A)).
Definition body p u := reaches mode c p u /\ exists cut rep l,
  (forall l p u, reaches mode c p u -> run cut rep c (cut p) l p u -> run cut rep c false l p u) /\
  open_reached E (program A) (env A) c l /\ run cut rep c false l p u.
Definition cursor := ProviderCursor.cursor (addr A) mode c body.

(** The promotion helper can change the machine state. We choose the
    matching IR state only when the adapter hands control to the body.
    If the body starts at a loop header, the restart proof supplies
    the next instruction there. *)
Lemma enter cut rep p u :
  (forall l q v, reaches mode c q v -> run cut rep c (cut q) l q v -> run cut rep c false l q v) ->
  ProviderCursor.cursor (addr A) mode c (fun q v => reaches mode c q v /\
    exists l, open_reached E (program A) (env A) c l /\ run cut rep c (cut q) l q v) p u -> cursor p u.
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
Lemma label p u n : cursor p u -> nth_error (code A) p = Some (Label (LSym n)) -> cursor (S p) u.
Proof.
  intros H At. inversion H as [p0 u0 Body|p0 u0 op suf args x Here]; subst; [|rewrite At in Here; discriminate].
  destruct Body as (Prefix & cut & rep & l & Restart & Path & Tree).
  change (SelectRun.tree (addr A) E pol BufferEntry.owned result (env A) (layout_of (program A)) c cut rep false l p u) in Tree.
  inversion Tree as [|l0 m p0 u0 name Here Move Tail| |]; subst; [|rewrite At in *; discriminate|rewrite At in *; discriminate].
  pose proof (proj1 (proj2 extend) _ _ _ _ Prefix At) as Next.
  apply ProviderCursor.handoff. split; [exact Next|]. exists cut,rep,m. split; [exact Restart|]. split; [|now apply Restart].
  eapply extend_run; [exact Path|now apply lift_run].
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
  change (SelectRun.tree (addr A) E pol BufferEntry.owned result (env A) (layout_of (program A)) c cut rep false l p u) in Tree.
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
      split; [eapply extend_run; eassumption|now apply Restart].
    + specialize (Halted h why v I Step). destruct why as [[k| |]| | | | |]; try exact I.
      destruct Halted as (last & o & _ & _ & _ & Done). now exists o,(lc_mem last).
  - destruct (leaves _ _ _ _ Ask) as (j & q & Hit & _). rewrite At in Here. assert (Eq : x = y) by congruence.
    rewrite <- Eq,Away in Hit. discriminate.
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
Lemma audit p u : built A -> In (IFunc (call_function c)) (program A) ->
  (exists fr, call_frame (call_function c) (call_arguments c) = Some fr) -> cursor p u ->
  recognised (code A) p /\ progress files locate relocate i p u /\
  exists ir, ir_reaches E (env A) c ir /\ forall access, amd64_attempts (addr A) p u access ->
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
  change (SelectRun.tree (addr A) E pol BufferEntry.owned result (env A) (layout_of (program A)) c cut rep false l p u) in Tree.
  pose proof (PacketAccess.audit E (program A) (env A) (addr A) c p u) as Check.
  inversion Tree as [|l0 m p0 u0 name Here Move Tail|l0 p0 u0 op suf args x Here Access Local Next Halted Progress|
    l0 p0 u0 op suf args accept x Here Access Leave Ask Resume]; subst; fold A in Here.
  - destruct (Check l Valid Covered Env Member Path) as [Rec Safe]; [intros; congruence|].
    split; [exact Rec|]. split; [|exact Safe]. intros op suf args At. fold A in At. congruence.
  - unfold x in *. destruct (permission_at _ _ _ _ _ _ _ _ Access) as (last & Move & Permit).
    destruct (Check last Valid Covered Env Member) as [Rec Safe]; [eapply extend_run; [exact Path|now apply lift_run]|intros op' suf' args' At; rewrite Here in At; injection At as <- <- <-; exact Permit|].
    split; [exact Rec|]. split; [|exact Safe]. intros op' suf' args' At. fold A in At. rewrite Here in At. injection At as <- <- <-.
    apply ordinary; [exact Local|]. intro h. destruct (Progress h I) as (act & v & Step). exists act,v.
    split; [exact Step|]. destruct act as [q|why]; [exact I|]. specialize (Halted h why v I Step).
    destruct why; try exact I. exact Halted.
  - unfold x in *. destruct (Check l Valid Covered Env Member Path) as [Rec Safe]; [intros op' suf' args' At; rewrite Here in At; injection At as <- <- <-; exact Access|].
    split; [exact Rec|]. split; [|exact Safe]. intros op' suf' args' At h. fold A in At. rewrite Here in At. injection At as <- <- <-.
    destruct (leaves _ _ _ _ Ask) as (j & q & Hit & Push). exact (ImagePolicy.push files locate relocate i p u j q _ Hit Push h).
Qed.
End Driver.
