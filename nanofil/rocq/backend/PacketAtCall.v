(** Both remote routes start at the same raw call. Only the ghost bindings
    have changed since the caller loaded the pointer. *)
From Backend Require ColdRequest PointerMode Rows ColdPointerCut.
From Stdlib Require Import String List ZArith Lia Relations Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Semantics ExternalMachine.
From Backend Require Import SelectTerms Plan Layout Regs Amd64Word Amd64Memory Amd64File Amd64Labels
  Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation SelectRep SelectStack SelectCall
  SelectDriver SelectRuntime SelectInv SelectFragment OpenLocated SelectImportLane SelectRouting
  SelectCrossEdge FunctionImage ImageViews Text SelectReturn SelectAccessStep SelectTrack SelectLayout
  SelectCopy SelectLiveness SelectFamilies SelectWindows LocatedTyped SelectDirect SelectReservation.
From Backend Require SelectMixed BufferedOrigin Lift DirectManifest NextChoice JointFamilies JointInvariant
  LibraryOffer PointerCut RootCallRow LiveRows
  BufferedBase BufferedInvoke BufferedLet FixedSender SelectImport OpenReplay
  SelectRetained SendCut.
Import ListNotations.
Local Open Scope Z_scope.
Section Run.
Context {extra : list Values.ptr}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Section Named.
Context {loader : option ColdRequest.snapshot}.
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Let E := Rows.effect loader extra L.
Local Open Scope string_scope.
Local Open Scope list_scope.
Theorem cut_named os (a:addresses (rt A) (output_lines os)) (route:routing a) c how priv parent u x st locals cs pt m fuel b q rest last d n args :
  let before := mkLConfig (mkLFrame (fn x) st locals None pt) cs m fuel in
  let call := mkCallSite (b_label b) (binding_of (context x) d) n args rest (b_jump b) in
  let ins := RawCall (binding_of (context x) d) (Tmp q) args in
  let l := at_inst (fn x) last locals cs (b_label b) (ins::rest) (b_jump b) m fuel in
  In x (items md) -> dynamic_packet x args = true -> BufferedBase.setup w md c priv ->
  BufferedInvoke.indexed (how:=how) w md os a ge priv E route c before (start os x) u ->
  active_frame w md os a priv parent before u -> local_path ge lo [] before l -> only_ghosts st last ->
  pending_locals l = pending_locals before -> SelectImport.indirect_site ge (config_of lo l) call ->
  (exists label code jump, pt = Exec label code jump) ->
  reached md ge c l /\ OpenReplay.open_replay LinkedIR.E_boundary md ge c l /\ open_reached E md ge c l /\
  exists xs, PointerCut.cut (extra:=extra) raw V providers i D how c l call xs.
Proof.
  intros before call ins l X Input Ready [Inv [Actual Trace]] State Steps Only Pending Site (label & code & jump & ->).
  pose proof Gates as (_ & _ & _ & _ & _ & _ & _ & (Pass & _) & _).
  pose proof Inv as [Facts Outside Origin Program Path Replay Back Anchor _ _ Roots Live Bank].
  pose proof Program as (Valid & Plain & Reads & Env).
  pose proof (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Ready)) as Public.
  destruct (carry_path_member _ _ _ _ _ _ Valid Plain Reads Env Public Path Steps) as [AtCall _].
  pose proof (BufferedInvoke.replay_steps _ _ _ _ _ Program Public Replay Steps) as CallReplay.
  pose proof (extend_run _ _ _ _ _ _ Actual (OpenLocated.lift_run _ _ _ _ _ (local_run _ _ _ _ _ Steps))) as Reached.
  split; [exact AtCall|]. split; [exact CallReplay|]. split; [exact Reached|].
  assert (AtFrame : active_frame w md os a priv parent l u).
  { pose proof State as [(pl & ctx & P & C & Body) _ _ _ _ _ _ _ _ _].
    destruct State. constructor; try assumption.
    exists pl,ctx. split; [exact P|]. split; [exact C|exact (ghost_body _ _ _ _ _ _ Only Body)]. }
  assert (Alive : SelectLocalState.live w md c l u).
  { unfold SelectLocalState.live,SelectLocalState.used_to in Live |- *.
    cbn [before l at_inst lc_frame lf_at SelectLocalState.remaining] in Live |- *.
    unfold pending_locals in Pending. cbn [before l at_inst lc_frame lf_at] in Pending.
    rewrite <- Pending in Live. exact Live. }
  unfold dynamic_packet in Input. rewrite !andb_true_iff in Input. destruct Input as [[_ Input] _].
  assert (Mixed : forallb (mixed_argument x) args = true).
  { rewrite forallb_forall in Input |- *. intros [k v] Hit. specialize (Input _ Hit). destruct k; try discriminate; simpl; auto. }
  destruct (RootCallRow.packet_at_call w md os a x c priv parent last locals cs b [] ins rest m fuel u args X (BufferedLet.typed _ _ _ _ _ _ Program Facts AtCall) AtFrame Mixed
    ltac:(intros tmp InT; now right) ltac:(intros; assumption)) as (xs & zs & Given).
  pose proof (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given) as Args.
  destruct Roots as (K & ro & arrays & _ & _ & _ & Wait & _).
  destruct (LiveRows.invocation (extra:=extra) raw locate units relocate V providers library provide marks i D c l call u Pass Program
    Public AtCall ltac:(destruct loader; [exact (ColdPointerCut.forget extra raw V providers i c l Reached)|exact Reached]) (ex_intro _ K (ex_intro _ ro Wait)) Alive Bank
    ltac:(exists ins; split; [reflexivity|right; now exists q])) as [Start RestRows].
  exists xs. split; [|exact (conj Site (conj Args RestRows))].
  destruct how as [|ys raw0]; [exact Start|].
  destruct Facts as [_ (_ & site1 & ys1 & (_ & Nonvar & _) & -> & _)].
  destruct Start as (ini & (fr & seed & z & Neg0 & Start0 & Load0 & Eq0) & Path0).
  exists ini. split; [|exact Path0]. exists fr,seed,z.
  split; [exact Neg0|]. split; [|now split]. cbn [BufferedOrigin.entry_frame] in Start0 |- *.
  unfold call_frame,packet_frame in *. now rewrite Nonvar in Start0 |- *.
Qed.
End Named.
Definition cut (Gates : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first) :=
  cut_named (loader:=None) (SendCut.named_before raw V providers _ _ _ _ _ _ _ _ Gates).
End Run.
