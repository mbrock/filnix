(** The variadic adapter can call another file itself or enter a local
    function that calls out. Both frames run under the same loader
    snapshot and keep the caller's chosen packet. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews SelectRouting
  Amd64Compiled Amd64AuditCompiler SelectDriver Located SelectFamilies SelectInv.
From Backend Require DirectManifest NextChoice JointFamilies JointInvariant JointPolicy ColdRequest ColdLinked
  ColdChosen ColdCrossing BufferedOrigin FixedActivation MissEntry RemoteExternal ConvertedCut BufferEntry
  ConvertedDelivery RemoteWide BufferedBase LibraryOffer Frozen ImageEnvironment.
Section Image.
Context {extra : list Values.ptr} {count : nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable start : id.
Variable first : function_call.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let E := ColdLinked.framed extra (NextChoice.links files owner).
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let actual := ColdCrossing.actual (extra:=extra) raw locate relocate V providers.
Let policy i D := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D (JointFamilies.ptr arms) actual.
Let route i D how := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i).
Definition external := forall i D c ys incoming K flags words ctx,
  let A := files i in let w := active_world V i D in let md := program A in let ge := env A in
  let how := BufferedOrigin.packet ys (call_arguments c) in
  entry i D c how -> FixedActivation.admission (at_file V start) (files start) first ->
  MissEntry.entry w md c K flags incoming ys words ctx ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a ge (table A) -> policy_of mode = policy_of (route i D how) ->
    forall x l pc u, site os md x l pc -> ConvertedCut.first E w md os a ge c ys c l pc u ->
    RemoteExternal.accepts raw locate units relocate V providers i library x = true ->
    run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge incoming) ge (layout_of md)
      (cuts os md) (ConvertedCut.first E w md os a ge c ys) c false l pc u.
Definition nested j := forall os d child call ys K ro words rc,
  let A := files j in let how := BufferedOrigin.packet ys (call_arguments child) in
  force_pieces (module_code_allocated (program A)) = Some os -> entry j d child how ->
  MissEntry.entry (active_world V j d) (program A) child K ro call ys words rc ->
  forall (a : addresses (rt A) (output_lines os)) (m : routing a),
    A = File (program A) (output_lines os) (rt A) a (env A) (table A) -> policy_of m = policy_of (route j d how) ->
    returns_outside a child /\ BufferedBase.support (active_world V j d) (program A) os a m child ->
    RemoteWide.remaining_with_stores E (active_world V j d) (program A) os a m (env A) child ys call.
End Image.
