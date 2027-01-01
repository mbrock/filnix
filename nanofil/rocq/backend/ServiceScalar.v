(** A scalar instruction can use a service reply before the caller
    checks another pointer. The ordinary instruction proof already
    describes the private writes. We carry the service history across
    those writes without assuming an ordinary run to the reply. *)
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64Labels Amd64StaticUsesLines Amd64ProcedureLoop Amd64LoopGuard
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectCall SelectDriver
  SelectInv SelectRouting SelectImportResult SelectFragment SelectLayout SelectMoves.
From Backend Require ServiceBack ServiceNext ServiceFirst ServiceDispatch ServiceBoundary ServiceReach
  ServiceConsumer ServiceCut SelectWindows SelectMapFlow RootDemand BufferedLet
  SelectRuntime ExitHistory SharedExit SelectFamilies BufferedOrigin PacketRoot.
Import ListNotations.

Section Scalar.
Context (extra : list Values.ptr) (svc : OpaqueService.service) (L : LinkedIR.links).
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a) (c : function_call).
Local Abbreviation E := (ServiceBoundary.effect extra svc L).
Local Abbreviation result := (SharedExit.at_label_by (ServiceBoundary.runs extra svc L) E w ge c).
Local Abbreviation cut := (ServiceReach.cut extra svc L md ge w os a true (services route w md) [] c).
Local Abbreviation trace := (ExitHistory.trace w E (call_memory c)).
Local Abbreviation run := (run_by route (OutsideStep:=E) FileCall.owned result ge (layout_of md) (cuts os md)).

Definition following x l pc (P : lconfig -> nat -> machine -> Prop) :=
  forall results next j v, SelectLiveness.local_path ge (layout_of md) results l next ->
    BufferedLet.fallthrough l next -> j = (pc + List.length (emitted x))%nat -> lc_mem next = lc_mem l ->
    (exists y, site os md y next j) ->
    cuts os md j = true -> lc_callers next = [] -> cut next j v -> trace (lc_mem next) ->
    frame_ready next -> active_frame w md os a c (call_machine c) next v -> reaches route c j v -> P next j v.

Lemma step fam x l pc u (P : lconfig -> nat -> machine -> Prop) :
  BufferedLet.scalar w md os a ge route fam -> SelectRuntime.origin_links w rt ->
  fam x = true -> site os md x l pc -> cuts os md pc = true -> lc_callers l = [] ->
  cut l pc u -> trace (lc_mem l) -> reaches route c pc u -> following x l pc P ->
  run (fun _ => P) c false l pc u.
Proof.
  intros Scalar Origins Ok Site At Empty Inv Trace Prefix Leaf.
  pose proof (ServiceReach.typed_cut extra svc L md ge w os a true _ [] c l pc u Inv) as Typed.
  pose proof (ServiceNext.history extra svc L w md os a ge _ [] c l pc u Inv) as Past.
  destruct Inv as [Ready Outside Origin Path Replay Map Phase Roots Program Live Bank].
  destruct (Scalar x c l pc u Ok Site At (or_introl Phase) Typed result c)
    as (s & successor & State & First & Stay & Nonempty & (Pos & Interior & Exit) & Fall & Impl).
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _). rewrite Empty in Chain.
  inversion Chain; subst.
  destruct Site as (Item & Fn & Listing & _).
  pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Here.
  specialize (Impl (bounds_at _ _ _ _ _ _ _ _ State) (here _ _ _ _ _ _ _ _ State)).
  assert (Run : run (fun _ next j v => reaches route c j v -> P next j v) c false l pc u).
  { unfold following in Leaf. destruct (emitted x) as [|line lines]; [contradiction|].
    refine (segment_local route c ge (layout_of md) (cuts os md) (fun _ next j v => reaches route c j v -> P next j v)
      _ _ l _ _ _ _ _ Stay (rt_refl _ _ _) Here eq_refl Interior (Impl pc Here)).
    intros dst next v j Reach [[Next Rep] [Effect Flow]] Dst.
    destruct (Exit dst next j Reach Next Dst) as ([Cut Begin] & Site & Frame).
    destruct Flow as (results & Local & Keep & Slots). pose proof Keep as [Same [_ Words]].
    pose proof (keep_frame _ _ _ _ _ _ _ _ _ _ Ready State Rep Effect) as Active.
    destruct (Fall dst next Next) as [-> Suffix].
    split; [exact Cut|]. intro Arrive. refine (Leaf results next j v Local Suffix Dst (proj1 Effect) Site Cut _ _ _ Frame Active Arrive).
    - now rewrite (proj1 (proj2 Effect)).
    - constructor; try assumption.
      + exact (ServiceConsumer.local extra svc L md ge c l next Path Reach).
      + exact (ServiceCut.replay_local extra svc L md ge c l next results Program
          (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Replay Local).
      + unfold backed. rewrite (proj1 (proj2 (proj2 (proj2 Effect)))). exact Map.
      + apply running; [exact Frame|now exists (call_machine c)|exact Begin].
      + eapply private_roots_except_aux_member; [exact Ready|exact State|exact Rep|exact Roots|exact Effect|exact Same|
          exact First|exact (fun b => proj2 (proj2 (proj2 Frame)) b None)|exact Origins|exact Program| |exact Live| | |].
        * rewrite Fn. exact (nth_error_In _ _ (proj1 (SelectWindows.item_facts _ _ Item))).
        * intros pl rc f Plan Ctx. unfold layout_of in Words. cbn [allocated_layout lo_place] in Words.
          unfold function_placement in Words. fold f in Words. rewrite Plan,Ctx in Words.
          intros d Good Free _. exact (Words _ (slot_align _ _ _ _ Good) Free).
        * intros K ro pl rc f Lower Ctx Meta BP [Current _]. rewrite BP in Current.
          eapply SelectMapFlow.flow_row; eassumption.
        * intros K ro Meta Old. destruct Program as (V & Plain & Reads & Env).
          eapply RootDemand.local_demands_body; [exact V|exact Plain|exact Reads|exact Env|exact Past|exact Local|exact Slots|
            exact (here _ _ _ _ _ _ _ _ State)|exact Rep|exact Meta|exact (proj1 Effect)|exact Old].
      + eapply keep_locals; [exact State|exact Rep|exact Live|exact First|exact (fun b => proj2 (proj2 (proj2 Frame)) b None)|exact Effect|exact Keep].
      + unfold balance in *. now rewrite Same,(proj1 Effect),(proj1 (proj2 Effect)).
    - now rewrite (proj1 Effect). }
  pose proof (SelectRouting.reached_by route _ _ _ _ _ _ _ _ _ _ _ Run Prefix) as Tree.
  eapply ServiceDispatch.lift; [| |exact Tree].
  - intros. assumption.
  - intros z j t [End Reach]. exact (End Reach).
Qed.

(** The caller identifies each instruction only after the previous
    one has produced its result. At length zero the caller supplies
    just the facts for the request or return at the current cut. *)
Fixpoint path (n : nat) (last : lconfig -> nat -> Prop) (l : lconfig) (pc : nat) : Prop :=
  match n with
  | O => last l pc
  | S k => exists fam x, BufferedLet.scalar w md os a ge route fam /\ fam x = true /\
      site os md x l pc /\ following x l pc (fun next j _ => path k last next j)
  end.

(** The ordinary driver stops at each cut. Its leaf carries the run
    from that cut, so the scalar prefix needs no service permissions. *)
Fixpoint segments (n : nat) (last : lconfig -> nat -> machine -> Prop) : lconfig -> nat -> machine -> Prop :=
  match n with
  | O => last
  | S k => run (fun _ => segments k last) c false
  end.

Theorem follow n l s pc facts last :
  let continue := ServiceBack.continues extra svc L w md os a ge route c l s (call_machine c) pc in
  SelectRuntime.origin_links w rt -> lc_callers l = [] ->
  (forall z j v, facts z j -> cuts os md j = true -> lc_callers z = [] -> cut z j v ->
    trace (lc_mem z) -> frame_ready z -> active_frame w md os a c (call_machine c) z v ->
    reaches route c j v -> last z j v) ->
  continue (fun start i _ => path n facts start i) -> continue (segments n last).
Proof.
  intros continue Origins Empty Finish [Begin Inputs]. split; [exact Begin|].
  intros ev st t start Same Move Inv Trace Frame Active Prefix.
  destruct Begin as (x & Item & At).
  pose proof (SelectWindows.cut_member os md x pc Item (or_introl At)) as Stop.
  assert (Plan : path n facts start pc) by exact (Inputs ev st t Same Move Inv Trace Frame Active Prefix).
  assert (CS : lc_callers start = []) by exact Empty.
  clear continue Inputs Same Move At Item Empty. clearbody start.
  revert start pc t Plan Stop CS Inv Trace Frame Active Prefix.
  induction n as [|k IH]; intros z j v Plan Stop CS Inv Trace Frame Active Prefix.
  - exact (Finish z j v Plan Stop CS Inv Trace Frame Active Prefix).
  - destruct Plan as (fam & y & Scalar & Ok & Site & Tail).
    refine (step fam y z j v _ Scalar Origins Ok Site Stop CS Inv Trace Prefix _).
    intros results next i u Local Suffix End Mem Here At Empty After History Control State Reach.
    exact (IH next i u (Tail results next i u Local Suffix End Mem Here At Empty After History Control State Reach)
      At Empty After History Control State Reach).
Qed.

(** Only the final guard needs an enabled request. Its packet may
    depend on every result in the scalar prefix. *)
Theorem then_send n l s pc x eb idx p P :
  let continue := ServiceBack.continues extra svc L w md os a ge route c l s (call_machine c) pc in
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> lc_callers l = [] ->
  continue (fun start i _ => path n (fun next j => exists q b,
    ServiceFirst.enabled extra svc L w md os a ge route c q b x eb idx p P next j) start i) ->
  continue (segments n (fun next j v => exists q b,
    ServiceFirst.segment extra svc L w md os a ge route c q b x eb idx p P next j v)).
Proof.
  intros continue Honest Built Unique Empty Plan.
  refine (follow n l s pc _ _ (SelectRuntime.linked_origins _ _ Honest) Empty _ Plan).
  intros next j v (q & b & Ready) _ _ After History Control State Reach.
  exists q,b. exact (ServiceFirst.send extra svc L w md os a ge route c q b x eb idx p P next j v
    Honest Built Unique After History Control State Reach Ready).
Qed.

(** An ordinary return discharges the exit contract itself. No further
    cut may ask the caller for another continuation. *)
Theorem then_return n l s pc :
  let continue := ServiceBack.continues extra svc L w md os a ge route c l s (call_machine c) pc in
  SelectRuntime.origin_links w rt -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> lc_callers l = [] ->
  BufferedOrigin.fixed_buffer c = false -> PacketRoot.adapter c = false ->
  continue (fun start i _ => path n (fun z j => exists x,
    SelectFamilies.fam_return x = true /\ site os md x z j /\ stays_on route (emitted x)) start i) ->
  continue (segments n (run (fun _ _ _ _ => False) c false)).
Proof.
  intros continue Origins Built Unique Empty Fixed Adapter Plan.
  refine (follow n l s pc _ _ Origins Empty _ Plan).
  intros z j v (x & Ret & Site & Stay) Stop CS Inv Trace _ _ Reach.
  exact (ServiceConsumer.direct_at extra svc L w md os a ge c z _ route x j v Inv Trace Built Unique
    Origins Ret Site Stop Reach CS Stay Fixed Adapter).
Qed.
End Scalar.
