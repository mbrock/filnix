(** We stop the root caller at its first service guard. Before that
    guard the processor can enter other files. Each outstanding call
    saves the caller's path, so a return can extend the right path. *)
From Stdlib Require Import List ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Values.
From Nanofil Require Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require BufferedOrigin DirectManifest NextChoice SendCut SelectRuntime Spine StackWindow ServiceDriver.
From Backend Require Amd64AuditCompiler Amd64Compiled Regs SelectRouting SelectDriver SelectScope SelectFamilies
  JointFamilies JointInvariant LibraryOffer OpaqueLoader OpaqueSite.
Import ListNotations.

Section Image.
Context {count : nat} {extra : list ptr}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> String.string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable root : id.
Variable first : function_call.
Variable evidence : @SendCut.evidence count.
Variable inv : list (@suspended count * BufferedOrigin.binding) -> id -> id -> SelectRuntime.footprint ->
  function_call -> BufferedOrigin.binding -> nat -> machine -> Prop.
Variable test : nat -> Prop.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let why := explains_extended_roots (extra:=extra) files locate units relocate V L root first.
Let lender := BufferedOrigin.lender first.
Let full := StackWindow.full lender.
Let run := reaches files locate relocate root first.
Let step := FunctionImage.step files locate relocate.
Let lines k := code (files k).
Let check := ServiceDriver.receipts (extra:=extra) raw locate units relocate V providers root first evidence.
Let walk := ServiceDriver.path step check lines.
Let covers := Spine.covers (extra:=extra) files locate units relocate V L root first inv.
Let save := Spine.suspend (extra:=extra) files locate units relocate V L root first lender inv evidence.
Definition same old log i := forall rest caller d c how, why old rest i caller d c how <-> why log rest i caller d c how.
Definition seen log i := exists rest caller d c how, why log rest i caller d c how.

Lemma append gate outer i log p u later q v : walk gate outer i log p u later q v ->
  forall last r z, walk gate outer i later q v last r z -> walk gate outer i log p u last r z.
Proof.
  intro Path. induction Path as [| | |g top k l pc m op suf args h j a b mid y t op' suf' args' h' w endlog dst out
    Check At Push Body _ Line Back All _ After]; intros; unfold walk in *; [assumption|eapply ServiceDriver.label; eauto|
    eapply ServiceDriver.move; eauto|eapply ServiceDriver.call; eauto].
Qed.

(** The root checks the rows it visits. A suspended caller has already
    checked its call instruction. We keep that check until its child
    returns, along with every possible explanation of the child. *)
Definition gate n := match n with O => test | S _ => fun _ => True end.
Fixpoint stack (n : nat) (log : list (@event count)) (i : id) (p : nat) (u : machine) : Prop :=
  match n with
  | O => i = root /\ exists start, label_pc (lines root) (call_label first) = Some start /\
      walk test true root [] start (call_machine first) log p u
  | S d => exists old k pc m op suf args h q v, let pushed := into k pc m i q :: old in
      stack d old k pc m /\ gate d pc /\ full m /\ full v /\ seen old k /\
      nth_error (lines k) pc = Some (Ins op suf args) /\
      step k pc h (Ins op suf args) m = Some (next i q (Some (into k pc m i q)),v) /\
      save old k pc m i q /\ same pushed log i /\ walk (fun _ => True) false i pushed q v log p u
  end.

Lemma extend n log i p u later q v : stack n log i p u -> same log later i ->
  walk (gate n) (Nat.eqb n O) i log p u later q v -> stack n later i q v.
Proof.
  destruct n as [|n].
  - intros [-> (start & Label & Path)] _ More. split; [reflexivity|]. exists start. split; [exact Label|].
    exact (append _ _ _ _ _ _ _ _ _ Path _ _ _ More).
  - intros (old & k & pc & m & op & suf & args & h & a & b & Stack & Gate & F & B & Seen & At & Push & Save & Same & Path) Next More.
    exists old,k,pc,m,op,suf,args,h,a,b. repeat (split; [assumption|]). split.
    + intros rest caller d c how. rewrite (Same rest caller d c how). apply Next.
    + exact (append _ _ _ _ _ _ _ _ _ Path _ _ _ More).
Qed.

Definition accepted log i k r z := forall rest caller d c how, why log rest i caller d c how ->
  Spine.matched evidence rest i caller d c how k r z.

(** Returning restores every caller that chose a child. Conversely,
    the return rule cannot create a new explanation for the caller. *)
Lemma pop n log i p u op suf args h k r z : stack (S n) log i p u -> full z ->
  nth_error (lines i) p = Some (Ins op suf args) ->
  step i p h (Ins op suf args) u = Some (next k r (Some (back i k r z)),z) -> accepted log i k r z ->
  let later := back i k r z :: log in stack n later k r z /\ covers later k r z /\ seen later k.
Proof.
  intros (old & j & pc & m & o & s & xs & tick & q & v & Stack & Gate & F & B & Seen & At & Push & Save & Same & Path)
    Full Line Back All later. unfold later. clear later.
  assert (Reply : check (into j pc m i q :: old) log i k r m v z).
  { split; [exact F|]. split; [exact B|]. split; [exact Full|]. intros rest caller d c how Child.
    pose proof (proj1 (Same _ _ _ _ _) Child) as Last. split; [exact Last|now apply All]. }
  destruct Seen as (tail & caller & d & c & way & Was).
  destruct (Save _ _ _ _ _ Was) as (_ & receive & who & D & child & bound & Child & _).
  destruct (All _ _ _ _ _ (proj1 (Same _ _ _ _ _) Child)) as (frame & prev & rest & Eq & K & R & _).
  injection Eq as E _ _. subst frame k r. cbn [owner resume] in *.
  pose proof (ServiceDriver.call step check lines (gate n) (Nat.eqb n O) j old pc m o s xs tick i q v log p u
    op suf args h z _ _ _ Gate At Push Path Line Back (fun _ => Reply)
    (ServiceDriver.here step check lines (gate n) (Nat.eqb n O) j _ (S pc) z)) as Trip.
  pose proof (proj2 (ServiceDriver.history (extra:=extra) raw locate units relocate V providers root first evidence
    _ _ _ _ _ _ _ _ _ Trip)) as Replay.
  assert (Restore : forall a b e f g, why old a j b e f g ->
    why (back i j (S pc) z :: log) a j b e f g /\ inv a j b e f g (S pc) z).
  { intros a b e f g Before. destruct (Save _ _ _ _ _ Before) as (-> & recv & dest & size & call & tag & New & Continue).
    pose proof (proj1 (Same _ _ _ _ _) New) as Last.
    destruct (All _ _ _ _ _ Last) as (fr & prev' & tail' & Match & _ & _ & Accept & Actual).
    injection Match as E H _. subst fr prev'. split; [|exact (Continue z Accept Actual Full Replay)].
    exact (resume_at files locate units relocate V L root first log a (Suspend j (S pc) e f recv) g i dest size call tag z Last Accept). }
  assert (Both : same old (back i j (S pc) z :: log) j).
  { intros a b e f g. split; [intro X; exact (proj1 (Restore _ _ _ _ _ X))|].
    intro After. inversion After; subst.
    match goal with H : _ |- _ => pose proof (proj2 (Same _ _ _ _ _) H) as Earlier end.
    inversion Earlier; subst; assumption. }
  split; [exact (extend _ _ _ _ _ _ _ _ Stack Both Trip)|]. split.
  - intros a b e f g X. exact (proj2 (Restore _ _ _ _ _ (proj2 (Both _ _ _ _ _) X))).
  - exists tail,caller,d,c,way. exact (proj1 (Restore _ _ _ _ _ Was)).
Qed.

Lemma height log rest i k d c how : why log rest i k d c how -> depth log (List.length rest).
Proof. intro X. induction X; cbn [List.length]; constructor; assumption. Qed.

Lemma unique (log : list (@event count)) n : depth log n -> forall m, depth log m -> n = m.
Proof.
  intro D. induction D; intros m Hm; inversion Hm; subst; auto.
  specialize (IHD (S m) ltac:(eassumption)). congruence.
Qed.

(** The stack rules apply only before the guard. The caller needs
    the decoder to preserve its stack mapping, and each child must
    justify a return to the frame that invoked it. *)
Variable guard : nat -> machine -> Prop.
Hypothesis Classify : forall log p u, run log root p u -> depth log O -> stack O log root p u -> test p \/ guard p u.
Hypothesis Keep : forall i, StackWindow.keeps lender (rt (files i)).
Hypothesis Mapped : full (call_machine first).
Hypothesis Start : forall p, label_pc (lines root) (call_label first) = Some p ->
  inv [] root root (SelectRuntime.registered_frame (at_file V root)) first BufferedOrigin.ordinary p (call_machine first).
Definition live n log i p u := stack n log i p u /\ seen log i /\ run log i p u /\ depth log n /\ gate n p /\ covers log i p u /\ full u.
Hypothesis Known : forall n log i p u, live n log i p u -> recognised (lines i) p.
Hypothesis SkipLine : forall n log i p u name, live n log i p u ->
  nth_error (lines i) p = Some (Label (LSym name)) -> covers log i (S p) u.
Hypothesis Inside : forall n log i p u op suf args h q v, live n log i p u ->
  nth_error (lines i) p = Some (Ins op suf args) ->
  step i p h (Ins op suf args) u = Some (next i q None,v) -> covers log i q v.
Hypothesis Push : forall n log i p u op suf args h j q v, live n log i p u -> full v ->
  nth_error (lines i) p = Some (Ins op suf args) ->
  step i p h (Ins op suf args) u = Some (next j q (Some (into i p u j q)),v) ->
  save log i p u j q /\ covers (into i p u j q :: log) j q v.
Hypothesis Back : forall n log i p u op suf args h j q v, live n log i p u -> full v ->
  nth_error (lines i) p = Some (Ins op suf args) ->
  step i p h (Ins op suf args) u = Some (next j q (Some (back i j q v)),v) -> accepted log i j q v.

(** Once we reach the guard, we keep the steps from it to the end of
    the given run. We do not apply a named instruction rule to any
    part of the service itself. *)
Definition suffix log p u later j q v := forall P : list (@event count) -> id -> nat -> machine -> Prop,
  P log root p u ->
  (forall l k r m name, P l k r m -> nth_error (lines k) r = Some (Label (LSym name)) -> P l k (S r) m) ->
  (forall l k r m op suf args h dst pc change t, P l k r m -> nth_error (lines k) r = Some (Ins op suf args) ->
    step k r h (Ins op suf args) m = Some (next dst pc change,t) ->
    P (match change with Some e => e::l | None => l end) dst pc t) -> P later j q v.
Definition stopped later j q v := exists start log p u,
  label_pc (lines root) (call_label first) = Some start /\ walk test true root [] start (call_machine first) log p u /\
  run log root p u /\ depth log O /\ guard p u /\ suffix log p u later j q v.
Definition position log i p u := stopped log i p u \/ exists n, live n log i p u.

Lemma arrive n log i p u : run log i p u -> depth log n -> stack n log i p u ->
  seen log i -> covers log i p u -> full u -> position log i p u.
Proof.
  intros Run Depth Stack Seen Cover Full. destruct n as [|n].
  - pose proof Stack as [Eq (start & At & Path)]. subst i. destruct (Classify _ _ _ Run Depth Stack) as [Test|Guard].
    + right. exists O. exact (conj Stack (conj Seen (conj Run (conj Depth (conj Test (conj Cover Full)))))).
    + left. exists start,log,p,u. repeat (split; [assumption|]). intros P Here _ _. exact Here.
  - right. exists (S n). exact (conj Stack (conj Seen (conj Run (conj Depth (conj I (conj Cover Full)))))).
Qed.

Theorem prefixes log i p u : run log i p u -> position log i p u.
Proof.
  intro Run. induction Run as [p At|log i p u name Run IH At|log i p u op suf args h j q change v Run IH At Go].
  - apply (arrive O); [now apply begin_at|constructor| | | |exact Mapped].
    + split; [reflexivity|]. exists p. split; [exact At|apply ServiceDriver.here].
    + do 5 eexists. constructor.
    + intros rest caller d c how Why. inversion Why; subst. now apply Start.
  - destruct IH as [(start & old & r & z & Begin & Path & Past & Zero & Guard & Via)|(n & Live)].
    + left. exists start,old,r,z. repeat (split; [assumption|]). intros P Here Skip Move.
      exact (Skip _ _ _ _ name (Via P Here Skip Move) At).
    + pose proof Live as (Stack & Seen & _ & Depth & Gate & Cover & Full).
      apply (arrive n); [eapply skip; eassumption|exact Depth| |exact Seen|exact (SkipLine n _ _ _ _ name Live At)|exact Full].
      eapply extend; [exact Stack|intros a b c d f; reflexivity|].
      eapply ServiceDriver.label; [exact Gate|exact At|apply ServiceDriver.here].
  - destruct IH as [(start & old & r & z & Begin & Path & Past & Zero & Guard & Via)|(n & Live)].
    + left. exists start,old,r,z. repeat (split; [assumption|]). intros P Here Skip Move.
      exact (Move _ _ _ _ op suf args h j q change v (Via P Here Skip Move) At Go).
    + pose proof Live as (Stack & Seen & _ & Depth & Gate & Cover & Full).
      pose proof (StackWindow.next_full files locate relocate lender i p h _ u j q change v (Keep i)
        (Known n _ _ _ _ Live op suf args At) Go Full) as Next.
      pose proof (execute files locate relocate root first log i p u op suf args h j q change v Run At Go) as Now.
      destruct (event_of files locate relocate _ _ _ _ _ _ _ _ _ Go) as [[Eq Event]|[Event|Event]]; subst change.
      * subst j. apply (arrive n); [exact Now|exact Depth| |exact Seen|exact (Inside n _ _ _ _ _ _ _ h _ _ Live At Go)|exact Next].
        eapply extend; [exact Stack|intros a b c d f; reflexivity|].
        eapply ServiceDriver.move; [exact Gate|exact At|exact Go|apply ServiceDriver.here].
      * destruct (Push n _ _ _ _ _ _ _ h _ _ _ Live Next At Go) as [Save Child].
        apply (arrive (S n)); [exact Now|now apply deeper| | |exact Child|exact Next].
        -- exists log,i,p,u,op,suf,args,h,q,v. repeat (split; [assumption|]).
           split; [intros a b c d f; reflexivity|apply ServiceDriver.here].
        -- destruct Seen as (rest & caller & d & c & how & Why).
           destruct (Save _ _ _ _ _ Why) as (_ & rec & who & size & call & tag & New & _). do 5 eexists. exact New.
      * pose proof (Back n _ _ _ _ _ _ _ h _ _ _ Live Next At Go) as All. destruct n as [|n].
        -- destruct Seen as (rest & caller & d & c & how & Why).
           destruct (All _ _ _ _ _ Why) as (frame & prev & tail & Eq & _). subst rest.
           discriminate (unique _ _ Depth _ (height _ _ _ _ _ _ _ Why)).
        -- destruct (pop n _ _ _ _ _ _ _ h _ _ _ Stack Next At Go All) as (After & Covers & Present).
           exact (arrive n _ _ _ _ Now (shallower _ _ _ _ _ _ Depth) After Present Covers Next).
Qed.

(** When the root reaches a line outside the ordinary and fast rows,
    the run has already reached the guard or is at the guard now.
    The witness includes the exact log that the service proof uses. *)
Theorem first_cut log p u : run log root p u -> depth log O -> ~ test p -> stopped log root p u.
Proof.
  intros Run Zero Other. destruct (prefixes _ _ _ _ Run) as [Found|(n & _ & _ & _ & Depth & Gate & _)]; [exact Found|].
  pose proof (unique _ _ Depth _ Zero) as Eq. subst n. contradiction.
Qed.
End Image.

(** The first cut can precede the state that we observed. We account
    for the service at that cut and keep the remaining steps separate.
    Those steps need not all belong to the service. *)
Section Dispatch.
Context {count : nat} {extra : list ptr} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> String.string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable root : id.
Variable first : function_call.
Variable evidence : @SendCut.evidence count.
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let A := files root.
Let D := SelectRuntime.registered_frame (at_file V root).
Let w := active_world V root D.
Let md := program A.
Let ordinary := BufferedOrigin.ordinary.
Variable linked : image_linked files locate units relocate.
Variable runtime : direct_services files locate V.
Context (os : list (list (list line))) (a : addresses (rt A) (Amd64AuditCompiler.output_lines os))
  (route : SelectRouting.routing a).
Let rows := ServiceDriver.covered raw locate units relocate V providers library root os.

Theorem first_dispatch s enabled initial expected (guard : nat -> machine -> Prop) later j q v :
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first ->
  SendCut.ordinary (extra:=extra) raw V providers evidence ->
  JointFamilies.DReturn (extra:=extra) raw locate units relocate V providers root first ->
  JointFamilies.Pop (extra:=extra) raw V providers ->
  JointFamilies.DirectRow (extra:=extra) raw locate units relocate V providers root first root D first ordinary ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers root first root D first ordinary ->
  Amd64Compiled.force_pieces (Regs.module_code_allocated md) = Some os ->
  A = File md (Amd64AuditCompiler.output_lines os) (rt A) a (env A) (table A) ->
  SelectRouting.policy_of route = SelectRouting.policy_of (SendCut.mode (extra:=extra) raw V providers
    (JointFamilies.ptr arms) locate units relocate root first evidence linked runtime root D ordinary) ->
  SelectScope.all_on (SelectFamilies.family_with true enabled) md s = true -> s (call_function first) = true ->
  SelectRuntime.ready w md first -> SelectRouting.services route w md first ->
  OpaqueLoader.check files locate root initial expected (Semantics.ge_opaque (env A)) = true -> OpaqueSite.runtime a w initial ->
  (forall p u, guard p u -> SelectDriver.cuts os md p = true) ->
  stopped (extra:=extra) raw locate units relocate V providers root first evidence rows guard later j q v ->
  exists log p u, guard p u /\ reaches files locate relocate root first log root p u /\ depth log O /\
    ImageExtended.explains_extended_roots (extra:=extra) files locate units relocate V
      (NextChoice.links files (DirectManifest.owner providers)) root first log [] root root D first ordinary /\
    ServiceDriver.service (extra:=extra) raw locate relocate V providers root first root D first os a route log p u initial expected /\
    suffix raw locate relocate V providers root log p u later j q v.
Proof.
  intros Named Exit Return Pop Direct Entry Built Listing Policy Checks Selected Ready Sites Loader Runtime Cut
    (pc & log & p & u & At & Path & Run & Zero & Guard & Via).
  destruct (ServiceDriver.first_service (extra:=extra) (arms:=arms) raw locate units relocate V providers root first
    evidence library provide marks linked runtime Named Exit Return Pop root D first Direct Entry os a route Built Listing
    Policy [] s enabled Checks Selected Ready Sites [] pc log p u initial expected At (begin_at _ _ _ _ _ _ At)
    (start_at _ _ _ _ _ _ _ _) Path (Cut _ _ Guard) Loader Runtime) as (_ & Why & _ & Account).
  exists log,p,u. exact (conj Guard (conj Run (conj Zero (conj Why (conj Account Via))))).
Qed.
End Dispatch.
