(** A caller can use a service reply in several instructions before it
    returns. Each machine instruction needs one reachable IR state that
    accounts for all its accesses, including any read before a trap. *)
From Stdlib Require Import List Relations ZArith.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64File Amd64Compiled Amd64AuditCompiler
  Amd64ProcedureLoop Amd64Labels Located LocatedAllocation LocatedLive LocatedNeed Gimso OpenLocated
  SelectTerms SelectRep SelectFile SelectDriver SelectInv SelectRouting.
From Backend Require ServiceFirst ServiceScalar ServiceBoundary ServiceReach ServiceReplay ServiceTyped
  ServiceLink OpaqueService PacketAccess SharedExit ExitHistory OpenReplay SelectRuntime SelectFamilies
  BufferedOrigin PacketRoot ServiceRequest ServiceBack SelectWindows.
Import ListNotations.

Section Caller.
Context (extra : list Values.ptr) (svc : OpaqueService.service) (L : LinkedIR.links)
  (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc) (c : function_call).
Local Abbreviation code := (output_lines os).
Local Abbreviation lo := (layout_of md).
Local Abbreviation E := (ServiceBoundary.effect extra svc L).
Local Abbreviation R := (ServiceBoundary.runs extra svc L).
Local Abbreviation reached := (ServiceReach.reached extra svc L md ge c).
Local Abbreviation route := (FileRun a hs).
Local Abbreviation result := (SharedExit.at_label_by R E w ge c).
Local Abbreviation run := (run_by route (OutsideStep:=E) FileCall.owned result ge lo (cuts os md)).

(** The guard need not be an entry label. We follow the same steps as
    [Amd64File.arrives] from that point, allowing any starting tick. *)
Inductive suffix (j : nat) (v : machine) : nat -> machine -> Prop :=
| here : suffix j v j v
| label pc u name : nth_error code pc = Some (Label (LSym name)) -> suffix j v (S pc) u -> suffix j v pc u
| move pc u op suf args tick i t : nth_error code pc = Some (Ins op suf args) ->
    file_step a (hs tick pc) pc (Ins op suf args) u = Some (Go i,t) -> suffix j v i t -> suffix j v pc u
| resume pc u op suf args tick why t i : nth_error code pc = Some (Ins op suf args) ->
    file_step a (hs tick pc) pc (Ins op suf args) u = Some (Halt why,t) ->
    resumes_at a (call_machine c) why t = Some i -> suffix j v i t -> suffix j v pc u.

Definition audited own j v :=
  recognised code j /\ exists fr fuel ir, call_frame (call_function c) (call_arguments c) = Some fr /\
    R ge (mkConfig fr [] (call_memory c) fuel) ir /\ forall access, amd64_attempts a j v access ->
      owns own rt code c ir v access \/ capability_permits ir access.

Definition safe own pc u := forall j v, suffix j v pc u -> forall op suf args,
  nth_error code j = Some (Ins op suf args) ->
  (forall tick, exists act t, file_step a (hs tick j) j (Ins op suf args) v = Some (act,t)) /\ audited own j v.

Lemma extend l next : reached l -> open_lreachable E ge lo l next -> reached next.
Proof.
  intros (fuel & init & first & Neg & Start & Run) Tail. exists fuel,init,first.
  split; [exact Neg|]. split; [exact Start|]. eapply rt_trans; [exact Run|].
  clear Run. induction Tail.
  - apply rt_step. now exists None.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Section Audit.
Hypothesis Program : program_ok md ge.
Hypothesis Member : In (IFunc (call_function c)) md.

Lemma inspect own l pc u op suf args : reached l -> nth_error code pc = Some (Ins op suf args) ->
  line_permission own a ge lo c l u (Ins op suf args) -> audited own pc u.
Proof.
  intros Path At Allow. destruct (permission_at _ _ _ _ _ _ _ _ Allow) as (last & Move & Permit).
  destruct (extend _ _ Path (lift_run _ _ _ _ _ Move)) as (fuel & init & first & _ & Start & Log).
  destruct Program as (V & Plain & Reads & [Module _]).
  destruct (ServiceReplay.allocated extra svc (ServiceLink.linked extra svc L) md V Plain Reads ge _ _ _ _ _ _
    Module Member Start last Log) as (ir & log & Exec & _ & Inv & Snapshot).
  rewrite <- Module in Inv,V,Plain,Reads.
  pose proof (proj1 (observe _ _ ge _ _ (needed_layout _ V Plain Reads) V Inv)) as Match.
  rewrite Module in Match.
  destruct (PacketAccess.matched own lo a c _ _ last ir Match Snapshot
    ltac:(intros o s xs Line; rewrite At in Line; injection Line as <- <- <-; exact Permit)) as [Known Safe].
  split; [exact Known|]. destruct Start as (fr & st & Frame & _ & -> & _).
  exists fr,fuel,ir. split; [exact Frame|]. split; [now exists log|exact Safe].
Qed.

Lemma consume {exit : FileCall.exit_contract} own (rep : function_call -> lconfig -> nat -> machine -> Prop) :
  (forall l pc u, reached l -> rep c l pc u -> safe own pc u) ->
  forall stop l pc u, SelectFile.segment (OutsideStep:=E) own exit a hs ge lo (cuts os md) rep c stop l pc u ->
    reached l -> safe own pc u.
Proof.
  intro Leaf. fix IH 5. intros stop l pc u Run Path.
  destruct Run as [l pc u End|l next pc u name At Steps Tail|l pc u op suf args At Allow Next Halt Progress].
  - exact (Leaf _ _ _ Path End).
  - intros j v Via o s xs Line. inversion Via; subst; try congruence.
    eapply (IH _ _ _ _ Tail (extend _ _ Path (lift_run _ _ _ _ _ Steps))); eassumption.
  - intros j v Via. inversion Via as [| |p z o s xs tick i t Line Step More|p z o s xs tick why t i Line Step Back More]; subst; try congruence.
    + intros o s xs Line. rewrite At in Line. injection Line as <- <- <-. split; [exact Progress|].
      exact (inspect _ _ _ _ _ _ _ Path At Allow).
    + rewrite At in Line. injection Line as <- <- <-.
      destruct (Next _ _ _ Step) as (m & Steps & Tail).
      exact (IH _ _ _ _ Tail (extend _ _ Path Steps) _ _ More).
    + rewrite At in Line. injection Line as <- <- <-. specialize (Halt _ _ _ Step).
      destruct why; try discriminate. contradiction.
Qed.

(** The copy gives the caller back its ordinary ownership. Neither the
    scalar instructions nor the return need either service read. *)
Local Abbreviation tail := (fun n => ServiceScalar.segments extra svc L w md os a ge route c n
  (run (fun _ _ _ _ => False) c false)).

Lemma ordinary n : forall l pc u, tail n l pc u -> reached l -> safe FileCall.owned pc u.
Proof.
  induction n as [|n IH]; intros l pc u Run Path.
  - refine (consume _ _ _ _ _ _ _ Run Path). intros z j v _ Bad. contradiction.
  - refine (consume _ _ _ _ _ _ _ Run Path). intros z j v Reach Rest. exact (IH z j v Rest Reach).
Qed.

Lemma combined n q b x eb idx p l pc u :
  ServiceFirst.segment extra svc L w md os a ge route c q b x eb idx p (tail n) l pc u ->
  reached l -> safe (ServiceFirst.grant extra svc L w md os a ge route c q b x eb idx p l pc) pc u.
Proof.
  intros Run Path. unfold ServiceFirst.segment in Run. cbn zeta in Run.
  apply ServiceFirst.erase in Run. refine (consume _ _ _ _ _ _ _ Run Path).
  intros z j v (fuel & init & first & Neg & Start & Steps) (o & mem & e & _ & _ & _ & next & Move & Rest).
  assert (Reach : reached next).
  { exists fuel,init,first. split; [exact Neg|]. split; [exact Start|].
    eapply rt_trans; [exact Steps|]. apply rt_step. exists (Some (ServiceRequest.reply q o mem)). exact Move. }
  intros i t Via op suf args At.
  destruct (ordinary n next j v Rest Reach i t Via op suf args At) as
    (Progress & Known & fr & k & ir & Frame & Exec & Safe).
  split; [exact Progress|]. split; [exact Known|]. exists fr,k,ir. split; [exact Frame|]. split; [exact Exec|].
  intros access Touch. destruct (Safe access Touch) as [[Owned|Other]|Cap].
  - left. left. now left.
  - left. now right.
  - now right.
Qed.
End Audit.

(** The guard is the first instruction covered here. Its input includes
    the caller's actual prefix and the supplier for this request. The
    site proof after each possible reply ends at a direct return. *)
Theorem first n q b x eb idx p l pc u :
  inv_by w md os a ge true route c l pc u ->
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) (lc_mem l) ->
  open_reached (ServiceFirst.paid extra L) md ge c l ->
  OpenReplay.open_replay (LinkedIR.E_link_roots extra L) md ge c l ->
  SelectRuntime.honest w rt -> frame_ready l -> active_frame w md os a c (call_machine c) l u ->
  reaches route c pc u -> force_pieces (module_code_allocated md) = Some os -> unique_labels code = true ->
  BufferedOrigin.fixed_buffer c = false -> PacketRoot.adapter c = false ->
  ServiceFirst.enabled extra svc L w md os a ge route c q b x eb idx p
    (fun z j _ => ServiceScalar.path extra svc L w md os a ge route c n (fun next i => exists y,
      SelectFamilies.fam_return y = true /\ site os md y next i /\ stays_on route (emitted y)) z j) l pc ->
  safe (ServiceFirst.grant extra svc L w md os a ge route c q b x eb idx p l pc) pc u.
Proof.
  intros Inv Trace Prior Replay Honest Control State Reach Built Unique Fixed Adapter Site.
  pose proof Inv as [Ready _ _ _ _ _ _ _ Program _ _].
  refine (combined Program (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) n q b x eb idx p l pc u _
    (ServiceTyped.linked_reach extra svc L md ge c l (ServiceFirst.prefix extra svc L md ge c l Prior))).
  refine (ServiceFirst.first extra svc L w md os a ge route c q b x eb idx p _ l pc u Inv Trace Prior Replay
    Honest Control State Reach Built Unique _).
  destruct Site as (st & locals & m & fuel & ord & off & op & dst & sig & size & cells & need & results & tag &
    Start & At & Laws & Item & Act & Dec & Ok & Res & Placed & Suffix & Input & Registered & Miss & Link & Args & Route & Rule & Continue).
  exists st,locals,m,fuel,ord,off,op,dst,sig,size,cells,need,results,tag.
  do 17 (split; [assumption|]).
  apply (ServiceScalar.then_return extra svc L w md os a ge route c n);
    first [assumption | reflexivity | exact (SelectRuntime.linked_origins _ _ Honest)].
Qed.
End Caller.
