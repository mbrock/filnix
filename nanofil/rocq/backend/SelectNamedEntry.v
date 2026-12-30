(** A single call in the source program can leave two extra return
    addresses on the stack. We record both so the function can
    return through the code that prepared its arguments. *)

From Stdlib Require Import List ZArith Lia.
From Backend Require SelectLocalStart.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Procedure Amd64Flow Amd64AuditCompiler
  Amd64AuditInterface Amd64StaticUsesLines Amd64File Amd64ProcedureLoop Located LocatedAllocation Gimso SelectLayout
  SelectRep SelectStack SelectCall SelectDriver SelectInv SelectHomes SelectSnapshotSeed SelectImportLane.
From Backend Require LocatedReplay SelectRuntime SelectSuspended SelectResult SelectRetained.
Import ListNotations.
Local Open Scope Z_scope.

Lemma enter w md os {rt} (a : addresses rt (output_lines os)) ge c f st label rest j cs m fuel pt parent before
    rc d entry mid outgoing alloc drop resume ls generic g first bs ys mem y body addr im x :
  let s := call_machine c in let lo := layout_of md in let pc := start os x in
  let lf := mkLFrame f st [] None (Exec label rest j) in
  let l := mkLConfig (mkLFrame f st [] None pt) cs m fuel in
  let callers := (lf,mkPending (SelectResult.result_binding rc d) None)::cs in
  let inner := child generic g ys mem y body addr in let t := call_machine inner in
  let fn' := private_body g in let bindings' := bindings fn' ys in
  let init := seed rt inner im (lo_place lo g) (SelectRetained.body_sources g) bindings' in
  let next := mkLConfig (mkLFrame g init (SelectLocalStart.pending g) None (Enter (b_label first) None)) callers mem fuel in
  SelectRuntime.preserves w (call_memory c) mem ->
  program_ok md ge -> SelectRuntime.ready w md c -> returns_outside a c /\ SelectRuntime.sites_for w md c a ->
  (exists i, label_pc (output_lines os) (call_label c) = Some i) -> reached md ge c l ->
  lreachable ge lo l next -> LocatedReplay.replay md ge c next -> fuel < 0 ->
  backed c before -> active_frame w md os a c parent l before -> rc_framed rc = true -> frame_link rc parent <> 0 ->
  (forall m fuel, saved_continuation md os a entry outgoing lf cs m fuel rc (General d) resume) ->
  fn_ret g = SelectResult.result_type rc d -> variadic_func g = true -> fn_blocks g = first::bs -> (local_objects g <> [] -> SelectRuntime.nested md) ->
  thunk_link md s cs parent before ls rc entry mid t outgoing alloc drop -> thunk_window md os a rc d g mid t drop ->
  In x (items md) -> fn x = g -> action x = Entry -> listing os (index x) g (lowered x) (context x) ->
  body_image g (lowered x) (context x) = Some im ->
  Forall2 (fun p z => word_at_class (fst p) z = Some z) (Abi.body_params g) ys ->
  loaded (lo_place lo g) bindings' init -> SelectCall.packet fn' ys t -> borrowed c inner ->
  (forall i, In (LocStack i) (inputs fn') -> 0 <= i) ->
  limit t - stack_slack + 8 <= stack t -> stack t mod 16 = 8 -> depth (context x) + 8 <= stack t ->
  backed c t -> chain md s callers t t (frame_link rc parent::ls) ->
  Forall2 (SelectSuspended.caller md rt t) callers (frame_link rc parent::ls) -> callers_linked w s t t ->
  SelectRetained.resident w md c next t -> rep os md (inv w md os a ge) c next pc t.
Proof.
  intros s lo pc lf l callers inner t fn' bindings' init next Reserved Program Ready External Origin Reach Path Replay Neg Back State
    Framed NZ Saved Ret Var Blocks Nested Link Window Member F EntryAt List Image Typed Load Packet Borrow Index Floor Align Depth
    Map Chain Parents Links Roots.
  split.
  - exists x. split; [exact Member|]. split; [now symmetry|]. split; [now rewrite F|].
    unfold matches. rewrite EntryAt,F. split; [reflexivity|now exists first,bs].
  - constructor; try assumption.
    + destruct Reach as (ticks & initial & start & Negative & First & Run). exists ticks,initial,start.
      split; [exact Negative|]. split; [exact First|exact (append_core _ _ _ _ _ Run Path)].
    + replace next with (SelectEntry.entry_state g init first callers mem fuel) by reflexivity.
      apply promoted with (inner:=inner). unfold promoted_entry. cbn zeta.
      split; [reflexivity|]. split; [exact Var|]. split; [discriminate|]. split; [exact Neg|].
      split; [now exists bs|]. split; [exact Nested|]. split; [exact Typed|]. split; [exact Load|].
      split; [exact Packet|]. split; [exact Borrow|]. split; [now exists (frame_link rc parent::ls)|].
      split; [exact Links|]. split.
      * right. right. exists inner,rc,d,resume,parent,before,ls,entry,mid,outgoing,alloc,drop.
        split; [reflexivity|]. split; [exact Borrow|]. split.
        { pose proof (limit_apart _ _ _ _ _ _ _ Ready (chain_nil md s s)) as Apart.
          destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & Limit & TLS).
          change (stack s + 8 <= tls t \/ tls t + 24 <= stack t). rewrite TLS. rewrite Limit in Floor.
          destruct Apart as [Low|High]; [right; eapply Z.le_trans; [exact Low|lia]|now left]. }
        split; [reflexivity|]. split; [exact Ret|]. split; [exact Var|]. split; [exact Saved|].
        split; [exact Link|]. split; [exact Window|]. split; [exact Framed|]. split; [exact NZ|].
        split; [exact Back|]. split; [reflexivity|]. split; [reflexivity|]. intros. destruct State. constructor; assumption.
      * split; [exact Floor|]. split; [exact Align|]. split; [exact Index|]. exists x,im.
        split; [exact Member|]. split; [exact F|]. split; [reflexivity|]. split; [exact Depth|].
        split; [exact Image|]. split; [reflexivity|now left].
    + intro Has. split; [intros; exact Var|]. split; [right; now apply Nested|exact Reserved].
    + now apply SelectBank.resume.
Qed.
