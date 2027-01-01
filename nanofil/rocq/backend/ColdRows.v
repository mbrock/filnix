(** The loader can admit a getter even when its declaration contains
    relocations. The scan checks all admitted names, but the ordinary
    provider contract covers only the original ones. Each body uses
    the same loader snapshot when it resumes from a call. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Compiled Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Located Gimso SelectTerms SelectRuntime SelectRep SelectInv SelectDriver SelectTrack
  SelectCrossEdge FunctionImage ImageViews Amd64AuditCompiler SelectFile SelectRouting.
From Backend Require DirectManifest NextChoice LinkedIR JointInvariant BufferedOrigin PacketRoot
  Lift ReturnCut RootKind RootCut AdapterCases ProviderDelivery BufferEntry Ledger OpenLocated.
From Backend Require BufferedBase FixedSender SharedExit SelectFamilies PacketShim JointPolicy PushPlan.
Import ListNotations.
From Backend Require Import SelectFamilies.
From Backend Require ColdChosen ColdRequest RemoteActual Frozen ImageEnvironment Joint JointFamilies
  LibraryOffer DirectGetter AdapterSplit BufferedItems BufferedTarget Rows ImageLocalBindings Dispatch SelectFree.
From Backend Require ColdLinked ColdCrossing.
From Backend Require ColdEntryHistory.
Section Image.
Context {extra : list Values.ptr} {count:nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable plain : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let ptr := JointFamilies.ptr arms.
Let E := ColdLinked.framed extra L.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let carries := ColdEntryHistory.carries (extra:=extra) raw locate relocate V providers T data hs storage frames gs.
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let actual := ColdCrossing.actual (extra:=extra) raw locate relocate V providers.
Let policy i D := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D ptr actual.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let mode i D how := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i).
Local Abbreviation test := (id -> list (list (list line)) -> plan_item -> bool).
Section Packet.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable m : routing a.
Definition buffered_item (arm:test) := forall x l p u inner,
  site os md x l p -> cuts os md p = true -> reaches m c p u -> item_start os md p ->
  BufferedBase.current w md os a how ge (BufferedBase.support w md os a m) [] c inner l p u ->
  OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) -> arm i os x = true ->
  run_by m (OutsideStep:=E) BufferEntry.owned (BufferedBase.result E w ge)
    ge (layout_of md) (cuts os md) (PacketShim.post os md c (BufferedBase.state w md os a how E ge m c [])
      (ptr i os x = true) (BufferedBase.either w md os a how E ge m c)) c false l p u.
End Packet.

(** The pointer test controls pending results. The instruction test
    may also select a named call that returns without a pending value. *)
Definition buffered (arm:test) := forall i D c how os, let A := files i in
  entry i D c how -> BufferedOrigin.fixed_buffer c = true ->
  FixedSender.ready (active_world V i D) (program A) c how ->
  force_pieces (module_code_allocated (program A)) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
    A = File (program A) (output_lines os) (rt A) a (env A) (table A) ->
    policy_of m = policy_of (mode i D how) -> buffered_item i D c how os a m arm.
Definition fixed (arm:test) := forall i D c os, let A := files i in let md := program A in let ge := env A in
  let w := active_world V i D in
  entry i D c BufferedOrigin.ordinary -> ready w md c -> force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of m = policy_of (mode i D BufferedOrigin.ordinary) ->
    forall x l pc u, site os md x l pc -> cuts os md pc = true -> reaches m c pc u ->
    tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true m)) c l pc u ->
    arm i os x = true ->
    run_by m (OutsideStep:=E) FileCall.owned (ReturnCut.result_by (Gimso.ir_runs E) w ge) ge (layout_of md) (cuts os md)
      (rep os md (fun d last j v =>
        tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true m)) d last j v \/
        ptr i os x = true /\ ((exists dest,
          tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_at_by w md os a ge true m [dest])) d last j v) \/
          tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (SelectFamilies.bridge w md os a ge true (services m w md))) d last j v))) c false l pc u.
Definition adapter (arm:test) := forall i D c (test:PacketRoot.adapter c = true) os, let A := files i in
  let md := program A in let ge := env A in let w := active_world V i D in
  entry i D c BufferedOrigin.ordinary -> force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
  A = File md (output_lines os) (rt A) a ge (table A) -> policy_of m = policy_of (mode i D BufferedOrigin.ordinary) ->
  forall x l p u inner, site os md x l p -> cuts os md p = true -> reaches m c p u -> item_start os md p ->
  RootCut.current w md os a ge true (RootKind.support w md os a m) [] c inner l p u ->
  OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) -> arm i os x = true ->
  run_by m (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge (layout_of md) (cuts os md)
    (PacketShim.post os md c (AdapterCases.state E w md os a ge m c [])
      (ptr i os x = true) (AdapterCases.either E w md os a ge m c)) c false l p u.

(** An ordinary caller has no pending result at a getter or a named
    external call. Both rules restore the same tracked state. *)
Definition ordinary (accept : id -> function_call -> list (list (list line)) -> module -> plan_item -> Prop) := forall i D c os, let A := files i in let md := program A in let ge := env A in
  let w := ImageViews.active_world V i D in
  entry i D c BufferedOrigin.ordinary -> SelectRuntime.ready w md c -> force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of m = policy_of (mode i D BufferedOrigin.ordinary) ->
    forall x l pc u, site os md x l pc -> cuts os md pc = true -> reaches m c pc u ->
    tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true m)) c l pc u ->
    accept i c os md x ->
    run_by m (OutsideStep:=E) FileCall.owned (ReturnCut.result_by (Gimso.ir_runs E) w ge) ge (layout_of md) (cuts os md)
      (rep os md (tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true m)))) c false l pc u.
Definition external := ordinary (fun i _ os md x => let route := Joint.choose_route raw units V providers locate relocate library marks i x in
  route <> Joint.internal /\ route <> Joint.reject /\ resumes os md x = []).
Definition getter := ordinary (fun i c os md x => DirectGetter.accepts (provide i) os md x = true /\
  carries i BufferedOrigin.ordinary c).

(** A packet caller may still owe the store of a returned lower.
    The adapter also handles a return to its public entry. *)
Section Rows.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable m : routing a.
Let row := AdapterSplit.with_effect raw V providers i D c os a m E.
Let named := BufferedTarget.named (extra:=extra) raw locate units relocate V providers library marks i D c BufferedOrigin.ordinary os.
Definition branches :=
  (forall d, AdapterCases.handles E w md os a ge m c [d] (fun _ _ => True)) /\
  AdapterCases.handles E w md os a ge m c [] (fun _ p => SelectInv.resume_suffix md os p) /\
  AdapterCases.silent E w md os a ge m c /\ row (fun x => Dispatch.handles md x = true) /\
  row (fun x => fam_return x = true /\ stays_on m (emitted x)) /\
  row (fun x => DirectGetter.accepts (provide i) os md x = true /\ DirectGetter.supply files locate relocate V i D (BufferedOrigin.lender c) (plain i) /\
    carries i BufferedOrigin.ordinary c) /\
  row (fun x => fam_call_for true md x = true /\ forallb (ImageLocalBindings.local_line (code A)) (emitted x) = true) /\
  row (fun x => fam_free md x = true /\ resumes os md x = [] /\ free_at files locate units relocate i /\
    ge_free ge = Memory.free_res /\ SelectFree.free_links w (addr A) md ge) /\ row named.
End Rows.
Definition cases := forall i D c (test:PacketRoot.adapter c = true) os, let A := files i in
  entry i D c BufferedOrigin.ordinary -> force_pieces (module_code_allocated (program A)) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
  A = File (program A) (output_lines os) (rt A) a (env A) (table A) -> policy_of m = policy_of (mode i D BufferedOrigin.ordinary) ->
  branches i D c os a m.
Section Body.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.
Variable os : list (list (list line)).
Variable a : addresses (rt A) (output_lines os).
Variable m : routing a.
Let row := BufferedItems.row E w md os a ge m how c.
Definition named := BufferedTarget.named (extra:=extra) raw locate units relocate V providers library marks i D c how os.
Definition buffer_branches :=
  row (fun x => DirectGetter.accepts (provide i) os md x = true /\
    DirectGetter.supply files locate relocate V i D (BufferedOrigin.lender c) (plain i) /\ carries i how c) /\
  row (fun x => fam_free md x = true /\ resumes os md x = [] /\ free_at files locate units relocate i /\
    ge_free ge = Memory.free_res /\ SelectFree.free_links w (addr A) md ge) /\ row named.
End Body.
Definition packet := forall i D c how os, let A := files i in
  entry i D c how -> BufferedOrigin.fixed_buffer c = true ->
  force_pieces (module_code_allocated (program A)) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
  A = File (program A) (output_lines os) (rt A) a (env A) (table A) -> policy_of m = policy_of (mode i D how) ->
  buffer_branches i D c how os a m.

(** The dispatcher uses one dynamic predicate across the three entries. *)
Definition dynamic arm := fixed arm /\ adapter arm /\ buffered arm.
Lemma combine left right : dynamic left -> dynamic right -> dynamic (fun i os x => left i os x || right i os x).
Proof.
  intros [F [A B]] [G [C D]]. split; [|split].
  - intros i d c os U md ge w Entry Ready Build a m Eq Policy x l p u Site Cut Reach Track Hit.
    apply orb_true_iff in Hit as [Hit|Hit]; [eapply F|eapply G]; eassumption.
  - intros i d c Test os U md ge w Entry Build a m Eq Policy x l p u inner Site Cut Reach Start Current Path Ledger Hit.
    apply orb_true_iff in Hit as [Hit|Hit]; [eapply A|eapply C]; eassumption.
  - intros i d c how os U Entry Test Ready Build a m Eq Policy x l p u inner Site Cut Reach Start Current Path Ledger Hit.
    apply orb_true_iff in Hit as [Hit|Hit]; [eapply B|eapply D]; eassumption.
Qed.
End Image.
