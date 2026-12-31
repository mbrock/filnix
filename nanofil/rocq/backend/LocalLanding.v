(** A single call in the source program can leave two extra return
    addresses on the stack. We record both so the function can
    return through the code that prepared its arguments. *)

From Stdlib Require Import List ZArith Lia Relations.
From Backend Require BufferedBase BufferedInvoke FixedSender BufferedOrigin BufferedSaved Ledger History OpenLocated.
From Backend Require SelectLocalStart.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Procedure Amd64Flow Amd64AuditCompiler
  Amd64AuditInterface Amd64StaticUsesLines Amd64File Amd64ProcedureLoop Located LocatedAllocation Gimso SelectLayout
  SelectRep SelectStack SelectCall SelectDriver SelectInv SelectHomes SelectSnapshotSeed SelectImportLane.
From Backend Require LocatedReplay SelectRuntime SelectSuspended SelectResult SelectRetained.
Import ListNotations.
Local Open Scope Z_scope.

Section CallerMode.
Context {how : BufferedOrigin.binding} {E : OpenIR.effect}.

Lemma enter w md os {rt} (a : addresses rt (output_lines os)) (mode : SelectRouting.routing a) ge c f st locals label rest j cs m fuel pt parent
    rc pd ls generic g first bs ys mem y body addr im x public before :
  let s := call_machine c in let lo := layout_of md in let pc := start os x in
  let lf := mkLFrame f st locals None (Exec label rest j) in
  let l := mkLConfig (mkLFrame f st locals None pt) cs m fuel in
  let callers := (lf,pd)::cs in
  let inner := child generic g ys mem y body addr in let t := call_machine inner in
  let fn' := private_body g in let bindings' := bindings fn' ys in
  let init := seed rt inner im (lo_place lo g) (SelectRetained.body_sources g) bindings' in
  let next := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) callers mem fuel in
  SelectLocalState.entry_credit w md c t g callers -> balance w true public (lc_frame next) callers mem ->
  program_ok md ge -> BufferedOrigin.buffered public = true -> FixedSender.ready w md public how ->
  returns_outside a public /\ BufferedBase.support w md os a mode public ->
  (exists i, label_pc (output_lines os) (call_label public) = Some i) -> reached md ge public l ->
  OpenLocated.open_reached E md ge public l -> Ledger.account w (call_memory public) m -> History.paid w m mem ->
  BufferedBase.anchor w md os a how public c before -> clos_refl_trans _ (BufferedSaved.write w md public c) before t ->
  lreachable ge lo l next -> LocatedReplay.replay md ge public next -> fuel < 0 ->
  variadic_func g = true -> fn_blocks g = first::bs -> (local_objects g <> [] -> SelectRuntime.nested md) ->
  (stack s + 8 <= tls t \/ tls t + 24 <= stack t -> returns_to w md os a c t g callers) ->
  In x (items md) -> fn x = g -> action x = Entry -> listing os (index x) g (lowered x) (context x) ->
  body_image g (lowered x) (context x) = Some im ->
  Forall2 (fun p z => word_at_class (fst p) z = Some z) (Abi.body_params g) ys ->
  loaded (lo_place lo g) bindings' init -> SelectCall.packet fn' ys t -> borrowed c inner ->
  (forall i, In (LocStack i) (inputs fn') -> 0 <= i) ->
  limit t - stack_slack + 8 <= stack t -> stack t mod 16 = 8 -> depth (context x) + 8 <= stack t ->
  FixedSender.backed public t -> chain md s callers t t (frame_link rc parent::ls) ->
  Forall2 (SelectSuspended.caller md rt t) callers (frame_link rc parent::ls) -> callers_linked w s t t ->
  SelectRetained.resident w md public next t -> rep os md (BufferedInvoke.indexed (how:=how) w md os a ge c E mode) public next pc t.
Proof.
  intros s lo pc lf l callers inner t fn' bindings' init next Credit Reserved Program Test Ready External Origin Reach Actual Account Paid Anchor Writes Path Replay Neg
    Var Blocks Nested Return Member F EntryAt List Image Typed Load Packet Borrow Index Floor Align Depth
    Map Chain Parents Links Roots.
  split.
  - exists x. split; [exact Member|]. split; [now symmetry|]. split; [now rewrite F|].
    unfold matches. rewrite EntryAt,F. split; [reflexivity|now exists first,bs].
  - split.
    2: { split; [|exact (Ledger.advance _ _ _ _ Account Paid)].
      destruct Actual as (z & init0 & fst0 & N & Begin & Steps).
      exists z,init0,fst0. split; [exact N|]. split; [exact Begin|]. eapply rt_trans; [exact Steps|now apply OpenLocated.lift_run]. }
    constructor; try assumption.
    + destruct Reach as (ticks & initial & start & Negative & First & Run). exists ticks,initial,start.
      split; [exact Negative|]. split; [exact First|exact (append_core _ _ _ _ _ Run Path)].
    + exact (BufferedBase.carry _ _ _ _ how _ _ _ _ Test Ready Anchor Writes).
    + discriminate.
    + left. split; [now exists x|]. replace next with (SelectEntry.entry_state g init first callers mem fuel) by reflexivity.
      apply promoted with (inner:=inner). unfold promoted_entry. cbn zeta.
      split; [exact Credit|]. split; [reflexivity|]. split; [exact Var|]. split; [discriminate|]. split; [exact Neg|].
      split; [now exists bs|]. split; [exact Nested|]. split; [exact Typed|]. split; [exact Load|].
      split; [exact Packet|]. split; [exact Borrow|]. split; [now exists (frame_link rc parent::ls)|].
      split; [exact Links|]. split.
      * apply Return. pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Ready Anchor) as Setup.
        destruct (BufferedBase.private_root _ _ _ _ Setup) as (Height & _ & Thread & Bound & _).
        destruct (BufferedBase.limits _ _ _ (BufferedBase.public _ _ _ _ Setup)) as (_ & Apart & _).
        destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & Limit & TLS).
        rewrite TLS. rewrite Limit in Floor. fold s in Height,Thread,Bound.
        destruct Apart; [right|left]; lia.
      * split; [exact Floor|]. split; [exact Align|]. split; [exact Index|]. exists x,im.
        split; [exact Member|]. split; [exact F|]. split; [reflexivity|]. split; [exact Depth|].
        split; [exact Image|]. split; [reflexivity|now left].
    + intro Has. split; [intros; left; exact Var|]. split; [right; now apply Nested|intro Bad; discriminate].
Qed.
End CallerMode.
