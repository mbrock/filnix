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
  ServiceRequest SharedExit ServiceDispatch ServiceGuard ServiceReplay ServiceLink ServiceOld
  SelectReturn SelectFileExit ReturnCut BufferedEvent PacketRoot SelectLiveness LocatedLive LocatedNeed
  LocatedSharedCaps ServiceLink OpaqueService ServiceSetup.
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

Lemma consume {exit : FileCall.exit_contract} own (rep : function_call -> lconfig -> nat -> machine -> Prop) :
  (forall l pc u, reached l -> prefix c pc u -> rep c l pc u -> safe own pc u) ->
  forall stop l pc u, SelectRun.tree a E policy own exit ge lo c (cuts os md) rep stop l pc u ->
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

Definition scoped_safe (own : ServiceSetup.permission) pc u := forall j v, suffix j v pc u -> forall op suf args,
  nth_error (code (files i)) j = Some (Ins op suf args) ->
  (forall h, exists act t, step j h (Ins op suf args) v = Some (act,t)) /\
  ServiceAccess.audited extra svc L os a ge c (own j) j v.

(** We check the instruction before following its successor. This
    keeps the permission at the actual PC even if a later instruction
    reaches the same register and memory state. *)
Lemma dispatch_line own : ServiceSetup.line_rule route own (fun _ _ _ _ _ => False) ge lo (cuts os md) c
    (fun _ l pc u => reached l -> prefix c pc u -> scoped_safe own pc u).
Proof.
  intros l pc u op suf args At Stay Permit Steps Path Prefix j v Via.
  assert (Here : nth_error (code (files i)) pc = Some (Ins op suf args)) by now rewrite Listing.
  unfold stays in Stay. rewrite Policy in Stay.
  change (ImagePolicy.leaves files locate relocate i (Ins op suf args) u = false) in Stay.
  unfold ImagePolicy.leaves in Stay. destruct (FunctionImage.foreign _ _ _ _ _ _) eqn:Local; [discriminate|].
  destruct (FunctionImage.outside_call _ _ _ _ _) eqn:Plain; [discriminate|].
  inversion Via as [| |p z o s xs h r y Line Step More]; subst; try congruence.
  - intros o s xs Line. rewrite Here in Line. injection Line as <- <- <-. split.
    + intro h. unfold FunctionImage.step,FunctionImage.routed_line. rewrite Local,Plain,Listing.
      cbn [addr SelectCrossEdge.rt code]. specialize (Steps h).
      destruct (file_step _ _ _ _ _) as [[[q|why] t]|] eqn:Go; [| |contradiction].
      * eexists. eexists. reflexivity.
      * destruct why as [[k| |]| | | | |]; try (eexists; eexists; reflexivity); [|contradiction Steps].
        destruct (locate k) as [[d r]|]; eexists; eexists; reflexivity.
    + exact (ServiceAccess.inspect extra svc L md os a ge c Program Member _ _ _ _ _ _ _ Path At (or_introl Permit)).
  - rewrite Here in Line. injection Line as <- <- <-.
    destruct (silent _ _ _ _ _ _ Step) as [_ Go]. unfold FunctionImage.routed_line in Go. rewrite Plain,Listing in Go.
    cbn [addr SelectCrossEdge.rt code] in Go. specialize (Steps h). rewrite Go in Steps.
    destruct Steps as (m & Move & Next).
    exact (Next (ServiceAccess.extend _ _ _ _ _ _ _ _ Path (lift_run _ _ _ _ _ Move))
      (extend _ _ _ _ _ _ _ _ Prefix Here Step) _ _ More).
Qed.

(** The matching service event advances the IR at the copy. From
    that point the scalar instructions and the return need only the
    caller's ordinary permissions. *)
Theorem combined n q b x eb idx p l pc u :
  reached l -> prefix c pc u ->
  ServiceFirst.segment extra svc L w md os a ge route c q b x eb idx p (tail n) l pc u ->
  scoped_safe (ServiceFirst.scoped os q x eb idx p pc
    (ServiceFirst.loan_at extra svc L w md os a ge route c q b x eb idx p l pc)) pc u.
Proof.
  intros Path Prefix Run. unfold ServiceFirst.segment in Run. cbn zeta in Run.
  refine (Run _ (dispatch_line _) _ Path Prefix).
  intros s start pos state Copy Reach0 Past0. apply as_tree in Copy. rewrite Policy in Copy.
  assert (Plain : safe FileCall.owned pos state).
  { refine (consume _ _ _ _ _ _ _ Copy Reach0 Past0).
    intros z j v (fuel & init & first & Neg & Start & Steps) Past (o & mem & e & _ & _ & _ & next & Move & Rest).
    assert (Reach : reached next).
    { exists fuel,init,first. split; [exact Neg|]. split; [exact Start|].
      eapply rt_trans; [exact Steps|]. apply rt_step. exists (Some (ServiceRequest.reply q o mem)). exact Move. }
    exact (ordinary n next j v Rest Reach Past). }
  intros r t Via op suf args At.
  destruct (Plain r t Via op suf args At) as
    (Progress & Known & fr & k & ir & Frame & Exec & Safe).
  split; [exact Progress|]. split; [exact Known|]. exists fr,k,ir. split; [exact Frame|]. split; [exact Exec|].
  intros access Touch. destruct (Safe access Touch) as [[Owned|Other]|Cap].
  - left. left. now left.
  - left. now right.
  - now right.
Qed.

(** The processor first reads the return address, then the image
    decides whether to resume a caller or leave the image. Both cases
    have the same file step and the same returned machine. *)
Definition returning j v k t := exists op suf args h,
  nth_error (code (files i)) j = Some (Ins op suf args) /\
  FunctionImage.foreign files locate relocate i (Ins op suf args) v = None /\
  file_step (addr (files i)) h j (FunctionImage.routed_line files locate relocate i (Ins op suf args)) v =
    Some (Halt (Procedure (Returned k)),t).

Section Return.
Variable j : nat.
Variable v : machine.
Variable k : Z.
Variable t : machine.
Hypothesis Ret : returning j v k t.
Local Abbreviation path := (open_lreachable E ge lo).
Definition finished_at (exit : FileCall.exit_contract) l := exists last o,
  path l last /\ lfinal ge lo last o /\ same_exit (Returned k) o /\ exit c (Returned k) t o (lc_mem last).

(** Every return either belongs to this segment or follows a leaf
    reached by the same machine steps. An outside reply advances the
    caller only through the continuation that accepted it. *)
Lemma until_cut own exit rep : forall stop l pc u,
  SelectRun.tree a E policy own exit ge lo c (cuts os md) rep stop l pc u ->
  prefix c pc u -> suffix j v pc u -> finished_at exit l \/
  exists z r y, path l z /\ prefix c r y /\ suffix j v r y /\ rep c z r y.
Proof.
  revert j v Ret. fix IH 8. intros j v Ret stop l pc u Tree Past Via.
  assert (Lines : code (files i) = output_lines os) by now rewrite Listing.
  assert (Earlier : forall m, path l m ->
    (finished_at exit m \/ exists z r y, path m z /\ prefix c r y /\ suffix j v r y /\ rep c z r y) ->
    finished_at exit l \/ exists z r y, path l z /\ prefix c r y /\ suffix j v r y /\ rep c z r y).
  { intros m Move [(last & o & Steps & Rest)|(z & r & y & Steps & Rest)].
    - left. exists last,o. split; [eapply rt_trans; eassumption|exact Rest].
    - right. exists z,r,y. split; [eapply rt_trans; eassumption|exact Rest]. }
  destruct Tree as [l pc u End|l next pc u name At Steps Tail|
    l pc u op suf args x At Allow Stay Next Halt Progress|l pc u op suf args accept x At Allow Leave Ask Resume].
  - right. exists l,pc,u. split; [apply rt_refl|]. now repeat split.
  - rewrite <- Lines in At. pose proof Ret as (o & s & xs & h & Line & _).
    inversion Via; subst; try congruence. destruct Past as (log & Run & Depth).
    apply (Earlier next (lift_run _ _ _ _ _ Steps)). eapply (IH _ _ Ret _ _ _ _ Tail); [|eassumption].
    exists log. split; [eapply FunctionImage.skip; eassumption|exact Depth].
  - unfold x in *. rewrite <- Lines in At. change (ImagePolicy.leaves files locate relocate i (Ins op suf args) u = false) in Stay.
    unfold ImagePolicy.leaves in Stay. destruct (FunctionImage.foreign _ _ _ _ _ _) as [[d r]|]; [discriminate|].
    destruct (FunctionImage.outside_call files locate relocate i (Ins op suf args)) eqn:Plain; [discriminate|].
    inversion Via as [| |p z o s xs h r y Line Step More]; subst; try congruence.
    + destruct Ret as (o & s & xs & h & Line & _ & Step). rewrite At in Line. injection Line as <- <- <-.
      unfold FunctionImage.routed_line in Step. rewrite Plain,Listing in Step.
      destruct (Halt h _ _ I Step) as (last & answer & Reach & Final & Same & Done).
      left. exists last,answer. split; [now apply lift_run|exact (conj Final (conj Same Done))].
    + rewrite At in Line. injection Line as <- <- <-.
      destruct (silent _ _ _ _ _ _ Step) as [_ Go]. unfold FunctionImage.routed_line in Go. rewrite Plain,Listing in Go.
      destruct (Next h r y I Go) as (m & Move & Tail).
      exact (Earlier m Move (IH _ _ Ret _ _ _ _ Tail (extend _ _ _ _ _ _ _ _ Past At Step) More)).
  - unfold x in *. rewrite <- Lines in At. inversion Via as [| |p z o s xs h r y Line Step More]; subst; try congruence.
    + destruct Ret as (o & s & xs & h & Line & No & Step). rewrite At in Line. injection Line as <- <- <-.
      destruct Ask as [Remote|(key & _ & _ & Answer)].
      * destruct (JointPolicy.leaves (private:=extra) raw locate units relocate V providers i D BufferedOrigin.ordinary arms
          Linked _ _ _ _ _ Remote) as (d & r & Hit & _). discriminate (eq_trans (eq_sym No) Hit).
      * destruct (Answer h) as [(out & Go & _)|(why & Stop & _)];
          [discriminate (eq_trans (eq_sym Step) Go)|discriminate (eq_trans (eq_sym Step) Stop)].
    + rewrite At in Line. injection Line as <- <- <-.
      destruct (proj2 (transfer _ _ _ _ Ask) h r y Step) as [Eq Reply]. subst r.
      pose proof (extend _ _ _ _ _ _ _ _ Past At Step) as Back.
      destruct (Resume y Reply Back) as (m & Move & Tail). exact (Earlier m Move (IH _ _ Ret _ _ _ _ Tail Back More)).
Qed.

Lemma finish_tail n : forall l pc u, tail n l pc u -> prefix c pc u -> suffix j v pc u -> finished_at result l.
Proof.
  induction n as [|n IH]; intros l pc u Run Past Via; cbn [ServiceScalar.segments] in Run;
    apply as_tree in Run; rewrite Policy in Run;
    destruct (until_cut _ _ _ _ _ _ _ Run Past Via) as [End|(z & r & y & Move & Reach & More & Rest)]; try exact End.
  - contradiction.
  - destruct (IH z r y Rest Reach More) as (last & o & Steps & End). exists last,o.
    split; [eapply rt_trans; eassumption|exact End].
Qed.
Local Abbreviation linked := (ServiceLink.linked extra svc L).

(** We split the source run at the reply that reached the copy. The
    suffix starts with that reply's bindings and output memory, and
    ends with the value and memory observed at the root return. *)
Definition replayed z ev answer m := exists fr fuel src e ir,
  call_frame (call_function c) (call_arguments c) = Some fr /\ (fuel < 0)%Z /\
  R ge (mkConfig fr [] (call_memory c) fuel) src /\ c_mem src = lc_mem z /\
  OpaqueService.returns extra svc ge src ev e /\
  R ge (OpaqueService.resume_ir src ev e) ir /\ final ge ir answer /\ c_mem ir = m.

Lemma replay_reply z next ev last answer : reached z ->
  OpaqueService.lstep_with extra E svc ge lo (Some ev) z next ->
  path next last -> lfinal ge lo last answer -> replayed z ev answer (lc_mem last).
Proof.
  intros (fuel & init & first & Neg & Start & Run) Move Tail Final.
  destruct Program as (Valid & Plain & Reads & [Module _]).
  destruct (ServiceReplay.allocated extra svc linked md Valid Plain Reads _ _ _ _ _ _ _ Module Member Start z Run)
    as (src & log & Begin & Track & Inv & _).
  destruct Start as (fr & st & Frame & _ & -> & _).
  assert (Mem : c_mem src = lc_mem z) by (inversion Inv; reflexivity).
  rewrite <- Module in Valid,Plain,Reads,Move,Tail,Final,Track,Inv.
  destruct (OpaqueService.simulate_cut extra E svc ge (Some ev) src z next Valid Plain Reads Track Inv Move)
    as (d & (e & Reply & ->) & Tracked & After & _).
  assert (Rest : forall state, LocatedSharedCaps.tracked (ge_module ge) state ->
    LocatedLive.invariant LocatedNeed.needed (layout_of (ge_module ge)) (ge_module ge) state next ->
    exists ir, R ge state ir /\ LocatedLive.invariant LocatedNeed.needed (layout_of (ge_module ge)) (ge_module ge) ir last).
  { clear Move Tracked After Final. induction Tail as [x y Step|x|x y endp Left IH Right More]; intros state T I.
    - destruct (OpaqueService.simulate_cut extra E svc ge None state x y Valid Plain Reads T I Step)
        as (ir & IR & _ & Match & _).
      destruct (proj2 (ServiceLink.project extra svc linked ge state ir) (ex_intro _ None IR)) as [events Edge].
      exists ir. split; [exists events; now apply ServiceLink.single|exact Match].
    - exists state. split; [exists []; apply ServiceLink.stay|exact I].
    - destruct (IH state T I) as (mid & [xs LeftRun] & Middle).
      destruct (More mid (ServiceReplay.history extra svc linked _ _ _ _ _ Valid Plain eq_refl LeftRun T) Middle)
        as (ir & [ys RightRun] & Match).
      exists ir. split; [exists (xs ++ ys)%list; eapply ServiceLink.join; eassumption|exact Match]. }
  destruct (Rest _ Tracked After) as (ir & End & Match).
  exists fr,fuel,src,e,ir. split; [exact Frame|]. split; [exact Neg|]. split; [now exists log|].
  split; [exact Mem|]. split; [exact Reply|]. split; [exact End|]. split.
  - exact (proj2 (LocatedLive.observe _ _ ge _ _ (needed_layout _ Valid Plain Reads) Valid Match) answer Final).
  - inversion Match. reflexivity.
Qed.

(** The registered helper delivers the very reply that the source
    consumes. Cleanup starts in the memory at the end of that replay. *)
Definition delivered q b := k = SelectReturn.caller_pc (call_machine c) /\
  exists z atpc before o mem answer m,
    prefix c atpc before /\ ServiceDispatch.receipt w md a c z q b atpc before o mem /\
    replayed z (ServiceRequest.reply q o mem) answer m /\ same_exit (Returned k) answer /\
    ReturnCut.result_by R w ge c (Returned k) t answer m.

Lemma finish n q b x eb idx p l pc u : SelectRuntime.ready w md c -> reached l -> prefix c pc u ->
  ServiceFirst.segment extra svc L w md os a ge route c q b x eb idx p (tail n) l pc u ->
  suffix j v pc u -> delivered q b.
Proof.
  intros Ready Reach Past Run Via. unfold ServiceFirst.segment in Run. cbn zeta in Run.
  apply ServiceFirst.erase in Run.
  apply as_tree in Run. rewrite Policy in Run.
  destruct (until_cut _ _ _ _ _ _ _ Run Past Via) as [(last & answer & _ & _ & _ & Bad)|
    (z & r & y & Steps & Here & More & o & mem & e & _ & _ & (Eq & atpc & before & At & Receipt) & next & Move & Rest)].
  - contradiction.
  - destruct (finish_tail n next r y Rest Here More) as (last & answer & Tail & Final & Same & Done).
    pose proof (replay_reply z next _ last answer (ServiceAccess.extend _ _ _ _ _ _ _ _ Reach Steps) Move Tail Final) as Replay.
    unfold reaches in At. rewrite Policy in At.
    pose proof (BufferedEvent.fixed _ _ _ Ready) as Fixed. apply Bool.orb_false_iff in Fixed as [Adapter Buffer].
    unfold SharedExit.at_label_by,BufferedOrigin.fixed_buffer in Done. rewrite Buffer,Adapter in Done.
    split; [exact (proj1 (ReturnCut.local_by R w ge) c k t answer _ Done)|].
    exists z,atpc,before,o,mem,answer,(lc_mem last). split; [exact At|]. split; [now rewrite Eq|].
    exact (conj Replay (conj Same Done)).
Qed.
End Return.
End Image.
