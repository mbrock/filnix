(** A nested callee must leave the local objects of suspended callers
    intact. We use the public call's reserve to pay for the new objects
    after accounting for the stack space the adapter took. *)
From Backend Require BufferedBase BufferedSegment BufferedFrame FixedSender BufferedLoan BufferedScan BufferedSaved.
From Backend Require BufferedOrigin.
From Stdlib Require Import List ZArith Lia Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Machine Identity.
From Backend Require Import Abi Located LocatedAllocation Gimso SelectDriver SelectLiveness SelectRuntime
  SelectLocalSpace SelectLocalState SelectRetained SelectRep SelectLifetime SelectBank.
From Backend Require Import Regs Amd64StaticUsesLines SelectEntry SelectInv.
From Backend Require PacketRoot RootSaved RootCut SelectRest SelectLocalStart.
Import ListNotations.
Local Open Scope Z_scope.

(** The IR run identifies the objects that belong to each saved [[frame]]. *)
Lemma older_names md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> In (IFunc (call_function c)) md -> reached md ge c l ->
  Forall (fun p => named (lf_fn (fst p)) (lf_locals (fst p))) (lc_callers l).
Proof.
  intros V Plain Reads Env Ready Path.
  destruct (reached_live_member _ _ _ _ V Plain Reads Env Ready Path)
    as (d & Link & _ & fuel & init & first & (fr & st & Frame & _ & -> & _) & Run).
  assert (Start : stack_ok (mkConfig fr [] (call_memory c) fuel)).
  { unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Frame as <-. split; [apply bindings_start|constructor]. }
  destruct (names_run _ _ _ Run Start) as [_ Names].
  destruct Link as [f e st' ls why pt cs ds m ticks D Member Stack].
  pose proof (LocatedLive.callers_match _ _ _ _ _ Stack) as Match.
  cbn [c_callers lc_callers] in Names |- *. clear -Match Names.
  induction Match as [|a b cs ds [[F [L _]] _] More IH]; constructor.
  - inversion Names; subst. rewrite <- F,<- L. unfold bindings_ok in *; tauto.
  - apply IH. now inversion Names.
Qed.

(** The private body has less credit than the public call. Any allocation
    it can afford fits above the objects we found in the saved frames. *)
Lemma nested_space w md ge c root s f cs st b m fuel pl rc u ls :
  let sy := module_symbols md in
  let l := entry_state f st b cs m fuel in
  BufferedBase.setup w md c root -> SelectRuntime.local_credit root <= SelectRuntime.local_credit c -> SelectRuntime.nested md ->
  SelectLocalState.body_credit w md root s f cs ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> SelectRep.chain md (call_machine root) cs s u ls ->
  SelectRetained.resident w md c l u -> program_ok md ge -> reached md ge c l ->
  balance w true c (lc_frame l) cs m ->
  SelectLocalSpace.room (SelectLocalState.local_cursor (fst (SelectRuntime.local_space w)) cs,
    snd (SelectRuntime.local_space w)) m (SelectLocalState.cost f).
Proof.
  intros sy l Start Paid Nested Credit P R Chain (K & ro & arrays & _ & _ & _ & [nodes [Wait _]] & _)
    (Valid & Plain & Reads & Env) Path Bank.
  specialize (Credit Nested pl rc P R). unfold SelectLocalState.paid_end in Credit.
  pose proof (BufferedBase.public _ _ _ _ Start) as Ready.
  pose proof (BufferedBase.member _ _ _ Ready) as MemberRoot.
  pose proof (older_names _ _ _ _ Valid Plain Reads Env MemberRoot Path) as Names.
  pose proof (SelectRest.older_cells w md K m ro u cs _ s ls nodes Chain Wait Names) as Older.
  pose proof (BufferedBase.locals _ _ _ Ready) as Init.
  pose proof (SelectRuntime.local_high _ _ _ Init Nested) as High.
  pose proof (SelectRuntime.local_stable _ _ _ Init (or_intror Nested)) as Stable.
  pose proof (SelectRuntime.nested_room _ _ _ Init Nested) as Room.
  assert (Base : SelectBank.base_spare w c (SelectLocalStart.pending f ++ flat_map (fun p => lf_locals (fst p)) cs) m).
  { intros H S n N Free. apply (Bank H S _ n (Z.le_refl _) N). now destruct (SelectRuntime.local_space w). }
  pose proof (SelectLocalSpace.budget_nonnegative (local_objects (call_function c))).
  destruct (Base High Stable (SelectRuntime.local_credit c) ltac:(unfold SelectRuntime.local_credit; lia) Room)
    as (Pos & Align & End & Top & Free).
  destruct (SelectRest.cursor_bounds (fst (SelectRuntime.local_space w)) cs) as [Low Mod].
  repeat split; try lia. intros x Range i r Found Life.
  destruct (Free x ltac:(lia) i r Found Life) as [Member|Outside]; [|exact Outside].
  rewrite map_app,in_app_iff in Member. destruct Member as [Pending|Saved].
  - unfold SelectLocalStart.pending in Pending. rewrite map_map in Pending. apply in_map_iff in Pending as [z [Bad _]]. discriminate.
  - destruct (Older i Saved) as (Below & e & Bound & At). rewrite At in Found. injection Found as <-. right. cbn. lia.
Qed.
