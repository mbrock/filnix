(** A linked caller may invoke a helper through a rewritten call. The
    processor still runs in the caller's file until the image records
    a call or return. We audit the instruction at that boundary too. *)
From Stdlib Require Import List String Relations ZArith.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64File Amd64AuditCompiler Located Gimso OpenLocated SelectTerms SelectFile SelectDriver
  SelectInv SelectRouting SelectCrossEdge ImageViews SelectRep.
From Backend Require SelectRun FunctionImage ImagePolicy JointPolicy NextChoice DirectManifest
  BufferedOrigin ServiceFirst ServiceScalar ServiceBoundary ServiceAccess ServiceReach
  ServiceRequest SharedExit.
Import ListNotations.

Section Image.
Context {count : nat} (raw : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (units : Fin.t count -> nat) (relocate : Fin.t count -> string -> option Z)
  (V : @views count) (providers : list (Term.name * Fin.t count)) (i : Fin.t count).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Local Abbreviation step := (FunctionImage.step files locate relocate i).
Local Abbreviation prefix := (ImagePolicy.prefix files locate relocate i).

(** A step without an event can only come from the routed file step.
    In particular, returning to a located address records a return
    even if that address belongs to this same file. *)
Lemma silent p h x u q v : step p h x u = Some (FunctionImage.next i q None,v) ->
  FunctionImage.foreign files locate relocate i x u = None /\
  file_step (addr (files i)) h p (FunctionImage.routed_line files locate relocate i x) u = Some (Go q,v).
Proof.
  unfold FunctionImage.step. destruct (FunctionImage.foreign _ _ _ _ _ _) as [[j r]|].
  - destruct (enter_local _ _ _ _) as [[[|] t]|]; discriminate.
  - destruct (file_step _ _ _ _ _) as [[[r|why] t]|] eqn:X; try discriminate.
    + intro Eq. inversion Eq; subst. now split.
    + destruct why as [[k| |]| | | | |k]; try discriminate; destruct (locate k) as [[j r]|]; discriminate.
Qed.

Inductive suffix (j : nat) (v : machine) : nat -> machine -> Prop :=
| here : suffix j v j v
| label p u name : nth_error (code (files i)) p = Some (Label (LSym name)) ->
    suffix j v (S p) u -> suffix j v p u
| move p u op suf args h q t : nth_error (code (files i)) p = Some (Ins op suf args) ->
    step p h (Ins op suf args) u = Some (FunctionImage.next i q None,t) ->
    suffix j v q t -> suffix j v p u.

Context (extra : list Values.ptr) (svc : OpaqueService.service) (D : SelectRuntime.footprint)
  (arms : JointPolicy.policy raw locate relocate V providers i).
Let w := active_world V i D.
Local Abbreviation policy := (JointPolicy.pol (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary arms).
Hypothesis Linked : FunctionImage.image_linked files locate units relocate.
Context (md : Syntax.module) (os : list (list (list line))) {rt : Amd64Flow.linkage}
  (a : addresses rt (output_lines os)) (ge : genv) (route : routing a) (c : function_call).
Hypothesis Listing : files i = File md (output_lines os) rt a ge (table (files i)).
Hypothesis Policy : policy_of route = policy.
Hypothesis Program : program_ok md ge.
Hypothesis Member : In (IFunc (call_function c)) md.
Local Abbreviation lo := (layout_of md).
Local Abbreviation E := (ServiceBoundary.effect extra svc L).
Local Abbreviation R := (ServiceBoundary.runs extra svc L).
Local Abbreviation reached := (ServiceReach.reached extra svc L md ge c).
Local Abbreviation result := (SharedExit.at_label_by R E w ge c).
Local Abbreviation run := (run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)).

Definition safe own pc u := forall j v, suffix j v pc u -> forall op suf args,
  nth_error (code (files i)) j = Some (Ins op suf args) ->
  (forall h, exists act t, step j h (Ins op suf args) v = Some (act,t)) /\
  ServiceAccess.audited extra svc L os a ge c own j v.

(** An outside answer advances the caller only if the rewritten
    instruction produced the accepted machine. A foreign call instead
    pushes the return address and ends this part of the audit. *)
Lemma transfer p x u accept : SelectRun.request policy c p x u accept ->
  (forall h, exists act t, step p h x u = Some (act,t)) /\
  forall h q t, step p h x u = Some (FunctionImage.next i q None,t) -> q = S p /\ accept t.
Proof.
  intros [Remote|(service & No & _ & Answer)].
  - destruct (JointPolicy.leaves (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary arms
      Linked c p x u accept Remote) as (j & q & Hit & Push).
    split; [exact (ImagePolicy.push files locate relocate i p u j q x Hit Push)|].
    intros h r t Step. destruct (silent _ _ _ _ _ _ Step) as [Away _]. discriminate (eq_trans (eq_sym Hit) Away).
  - split.
    + intro h. unfold FunctionImage.step. fold owner files in No,Answer. rewrite No. destruct (Answer h) as [(t & Go & _)|(why & Stop & _)];
        [rewrite Go|rewrite Stop]; eexists; eexists; reflexivity.
    + intros h q t Step. destruct (silent _ _ _ _ _ _ Step) as [_ Go].
      fold owner files in Answer. destruct (Answer h) as [(v & Back & Accept)|(why & Stop & _)]; [|discriminate (eq_trans (eq_sym Go) Stop)].
      rewrite Go in Back. injection Back as Q T. subst q t. now split.
Qed.

Lemma extend p u op suf args h q t : prefix c p u -> nth_error (code (files i)) p = Some (Ins op suf args) ->
  step p h (Ins op suf args) u = Some (FunctionImage.next i q None,t) -> prefix c q t.
Proof.
  intros (log & Past & Depth) At Step. exists log. split; [|exact Depth].
  exact (FunctionImage.execute files locate relocate i c log i p u op suf args h i q None t Past At Step).
Qed.

Lemma consume own (rep : function_call -> lconfig -> nat -> machine -> Prop) :
  (forall l pc u, reached l -> prefix c pc u -> rep c l pc u -> safe own pc u) ->
  forall stop l pc u, SelectRun.tree a E policy own result ge lo c (cuts os md) rep stop l pc u ->
    reached l -> prefix c pc u -> safe own pc u.
Proof.
  intro Leaf. fix IH 5. intros stop l pc u Run Path Prefix.
  assert (Lines : code (files i) = output_lines os) by now rewrite Listing.
  destruct Run as [l pc u End|l next pc u name At Steps Tail|
    l pc u op suf args x At Allow Stay Next Halt Progress|l pc u op suf args accept x At Allow Leave Ask Resume].
  - exact (Leaf _ _ _ Path Prefix End).
  - rewrite <- Lines in At. intros j v Via o s xs Line. inversion Via; subst; try congruence.
    destruct Prefix as (log & Past & Depth).
    assert (Past' : prefix c (S pc) u) by (exists log; split; [eapply FunctionImage.skip; eassumption|exact Depth]).
    eapply (IH _ _ _ _ Tail (ServiceAccess.extend _ _ _ _ _ _ _ _ Path (lift_run _ _ _ _ _ Steps)) Past'); eassumption.
  - unfold x in *. change (ImagePolicy.leaves files locate relocate i (Ins op suf args) u = false) in Stay.
    unfold ImagePolicy.leaves in Stay. destruct (FunctionImage.foreign files locate relocate i (Ins op suf args) u) eqn:Local; [discriminate|].
    destruct (FunctionImage.outside_call files locate relocate i (Ins op suf args)) eqn:Plain; [discriminate|].
    pose proof At as Here. rewrite <- Lines in Here. intros j v Via.
    inversion Via as [| |p z o s xs h q t Line Step More]; subst; try congruence.
    + intros o s xs Line. rewrite Here in Line. injection Line as <- <- <-. split.
      * intro h. unfold FunctionImage.step,FunctionImage.routed_line. rewrite Local,Plain,Listing.
        cbn [addr SelectCrossEdge.rt code]. destruct (Progress h I) as ([q|why] & t & Step); rewrite Step.
        -- eexists. eexists. reflexivity.
        -- pose proof (Halt h why t I Step) as Ended.
           destruct why as [[k| |]| | | | |]; try (eexists; eexists; reflexivity); [|contradiction Ended].
           destruct (locate k) as [[j r]|]; eexists; eexists; reflexivity.
      * exact (ServiceAccess.inspect extra svc L md os a ge c Program Member _ _ _ _ _ _ _ Path At Allow).
    + rewrite Here in Line. injection Line as <- <- <-.
      destruct (silent _ _ _ _ _ _ Step) as [_ Go]. unfold FunctionImage.routed_line in Go. rewrite Plain,Listing in Go.
      destruct (Next h q t I Go) as (m & Move & Tail).
      exact (IH _ _ _ _ Tail (ServiceAccess.extend _ _ _ _ _ _ _ _ Path Move)
        (extend _ _ _ _ _ _ _ _ Prefix Here Step) _ _ More).
  - unfold x in *. destruct (transfer _ _ _ _ Ask) as [Progress Continue].
    pose proof At as Here. rewrite <- Lines in Here. intros j v Via.
    inversion Via as [| |p z o s xs h q t Line Step More]; subst; try congruence.
    + intros o s xs Line. rewrite Here in Line. injection Line as <- <- <-. split; [exact Progress|].
      exact (ServiceAccess.inspect extra svc L md os a ge c Program Member _ _ _ _ _ _ _ Path At (or_introl Allow)).
    + rewrite Here in Line. injection Line as <- <- <-.
      destruct (Continue h q t Step) as [Eq Reply]. subst q.
      pose proof (extend _ _ _ _ _ _ _ _ Prefix Here Step) as Back.
      destruct (Resume t Reply Back) as (m & Move & Tail).
      exact (IH _ _ _ _ Tail (ServiceAccess.extend _ _ _ _ _ _ _ _ Path Move) Back _ _ More).
Qed.

Local Abbreviation tail := (fun n => ServiceScalar.segments extra svc L w md os a ge route c n
  (run (fun _ _ _ _ => False) c false)).

Lemma ordinary n : forall l pc u, tail n l pc u -> reached l -> prefix c pc u -> safe FileCall.owned pc u.
Proof.
  induction n as [|n IH]; intros l pc u Run Path Prefix; cbn [ServiceScalar.segments] in Run;
    apply as_tree in Run; rewrite Policy in Run; refine (consume _ _ _ _ _ _ _ Run Path Prefix).
  - intros z j v _ _ Bad. contradiction.
  - intros z j v Reach Past Rest. exact (IH z j v Rest Reach Past).
Qed.

(** The matching service event advances the IR at the copy. From
    that point the scalar instructions and the return need only the
    caller's ordinary permissions. *)
Theorem combined n q b x eb idx p l pc u :
  reached l -> prefix c pc u ->
  ServiceFirst.segment extra svc L w md os a ge route c q b x eb idx p (tail n) l pc u ->
  safe (ServiceFirst.grant extra svc L w md os a ge route c q b x eb idx p l pc) pc u.
Proof.
  intros Path Prefix Run. unfold ServiceFirst.segment in Run. cbn zeta in Run.
  apply as_tree in Run. rewrite Policy in Run. refine (consume _ _ _ _ _ _ _ Run Path Prefix).
  intros z j v (fuel & init & first & Neg & Start & Steps) Past (o & mem & e & _ & _ & next & Move & Rest).
  assert (Reach : reached next).
  { exists fuel,init,first. split; [exact Neg|]. split; [exact Start|].
    eapply rt_trans; [exact Steps|]. apply rt_step. exists (Some (ServiceRequest.reply q o mem)). exact Move. }
  intros r t Via op suf args At.
  destruct (ordinary n next j v Rest Reach Past r t Via op suf args At) as
    (Progress & Known & fr & k & ir & Frame & Exec & Safe).
  split; [exact Progress|]. split; [exact Known|]. exists fr,k,ir. split; [exact Frame|]. split; [exact Exec|].
  intros access Touch. destruct (Safe access Touch) as [[Owned|Other]|Cap].
  - left. left. now left.
  - left. now right.
  - now right.
Qed.
End Image.
