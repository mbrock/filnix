(** The caller may enter through a fixed entry, an adapter or a
    buffered entry. A new call rule must let each caller resume with
    the same guarantees about its frame. *)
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
Section Image.
Context {extra : list Values.ptr}.
Context {count:nat}.
Variable pointer : JointInvariant.test count.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let E := LinkedIR.E_link_roots extra L.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let mode_by evidence i D how := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how
  (JointInvariant.policy_by (extra:=extra) pointer raw locate units relocate V providers start first evidence i D)
  Linked (Services i).
Let actual := PushPlan.actual (extra:=extra) raw V providers.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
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
  run_by m (OutsideStep:=E) BufferEntry.owned (SharedExit.at_label (extra:=extra) raw V providers i D c)
    ge (layout_of md) (cuts os md) (PacketShim.post os md c (BufferedBase.state w md os a how E ge m c [])
      (pointer i os x = true) (BufferedBase.either w md os a how E ge m c)) c false l p u.
End Packet.
Definition buffered_by evidence (arm:test) := forall i D c how os, let A := files i in
  entry i D c how -> BufferedOrigin.fixed_buffer c = true ->
  FixedSender.ready (active_world V i D) (program A) c how ->
  force_pieces (module_code_allocated (program A)) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
    A = File (program A) (output_lines os) (rt A) a (env A) (table A) ->
    policy_of m = policy_of (mode_by evidence i D how) -> buffered_item i D c how os a m arm.
Definition buffered := buffered_by actual.
(** The fast return cut precedes the instructions that save a pointer's
    [[lower]]. Only a pointer call can leave one such result pending.
    A pointer call can also reach a public entry before the shim loads
    the stack arguments. Each case retains the history and reachable IR state. *)
Definition fixed_by evidence (arm:test) := forall i D c os, let A := files i in let md := program A in let ge := env A in
  let w := active_world V i D in
  entry i D c BufferedOrigin.ordinary -> ready w md c -> force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
    A = File md (output_lines os) (rt A) a ge (table A) ->
    policy_of m = policy_of (mode_by evidence i D BufferedOrigin.ordinary) ->
    forall x l pc u, site os md x l pc -> cuts os md pc = true -> reaches m c pc u ->
    tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true m)) c l pc u ->
    arm i os x = true ->
    run_by m (OutsideStep:=E) FileCall.owned (ReturnCut.result (extra:=extra) L w ge) ge (layout_of md) (cuts os md)
      (rep os md (fun d last j v =>
        tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true m)) d last j v \/
        pointer i os x = true /\ ((exists dest,
          tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_at_by w md os a ge true m [dest])) d last j v) \/
          tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (SelectFamilies.bridge w md os a ge true (services m w md))) d last j v))) c false l pc u.
Definition fixed := fixed_by actual.
Definition adapter_by evidence (arm:test) := forall i D c (test:PacketRoot.adapter c = true) os, let A := files i in
  let md := program A in let ge := env A in let w := active_world V i D in
  entry i D c BufferedOrigin.ordinary -> force_pieces (module_code_allocated md) = Some os ->
  forall (a:addresses (rt A) (output_lines os)) (m:routing a),
  A = File md (output_lines os) (rt A) a ge (table A) -> policy_of m = policy_of (mode_by evidence i D BufferedOrigin.ordinary) ->
  forall x l p u inner, site os md x l p -> cuts os md p = true -> reaches m c p u -> item_start os md p ->
  RootCut.current w md os a ge true (RootKind.support w md os a m) [] c inner l p u ->
  OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) -> arm i os x = true ->
  run_by m (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge (layout_of md) (cuts os md)
    (PacketShim.post os md c (AdapterCases.state E w md os a ge m c [])
      (pointer i os x = true) (AdapterCases.either E w md os a ge m c)) c false l p u.
Definition adapter := adapter_by actual.
(** The [ptr] test opens the cursor only for pointer calls, while
    [dyn] selects both pointer calls and local variadic calls. *)
Definition handles arm := fixed arm /\ adapter arm /\ buffered arm.
Lemma empty : handles (fun _ _ _ => false).
Proof. split; [unfold fixed,fixed_by|split; [unfold adapter,adapter_by|unfold buffered,buffered_by,buffered_item]]; intros; discriminate. Qed.
End Image.
