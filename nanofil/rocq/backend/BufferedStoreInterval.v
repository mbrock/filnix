(** A pointer store can stop for collection twice. The first call
    reserves an [[aux]] array and the second tells the collector
    about the new pointer. Before writing either word, the processor
    reloads the array address and the operands from the stack. *)
From Backend Require BufferedFrame BufferedPins FixedSender.

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs EmitInst Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64StaticUsesLines Amd64LoopGuard Amd64Labels
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectCopy SelectFile SelectFragment SelectMoves
  SelectStoreState SelectStoreSlow SelectStoreMoves SelectRoutes SelectStoreBarrier SelectStoreEnsure SelectMap.
From Backend Require Import SelectRouting.
From Backend Require RootSaved ProviderRoot PacketRoot PacketTransfer BufferEntry.
From Backend Require Import SelectStoreInterval.
From Backend Require Import BufferedStoreState BufferedStoreSlow BufferedStoreMoves BufferedStoreBarrier BufferedStoreEnsure.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The collector sees the operands of the original check even when
    the first call has changed the registers. Each return can shrink
    the set of objects that the program still holds. *)
Theorem store_interval_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c inner ge (mode : routing a) rep pc u
    w md K ro arrays s f st locals cs b ins j m fuel pl rc base block index v addr aux :
  let code := output_lines os in let cut := cuts os md in let l := at_inst f st locals cs b ins j m fuel in
  let pm := function_placement (Abi.module_symbols md) f in
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) cut rep c in
  store_site_by a mode w md c inner f pl rc base m -> active_frame w md os a inner s l u -> BufferedFrame.intact c inner u -> FixedSender.backed c u ->
  retained_on w md c l u K ro arrays -> demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
  suspended_demands w md c l u K ro -> mapped_slots w (call_machine c) K m u -> lock_state w (bytes u) (tls (call_machine c)) = released ->
  local_roots w md c l u K ro -> SelectLocalState.live w md c l u -> SelectAuxPrivate.headers f pl rc s u ->
  (forall J, demands w md J m ro u (lc_frame l) (get_reg S64 RBP u) [] -> J base) -> get_reg S64 RCX u = Values.addr base ->
  slot (rc_cx rc) KAux = Some aux -> slot_ok rc s u aux ->
  (forall n k, In (n,k) (pm_temps pm) -> ~ occupies pm n k (HSlot aux)) -> lower_form rc s u v ->
  unique_labels code = true -> reaches mode c pc u ->
  placed_at code pc (flat_map (rpointer_store_effect rc block index v addr) [AuxEnsure; LowerBarrier]) ->
  (forall i, (pc < i < pc+19)%nat -> cut i = false) ->
  (forall t (K' : tracked) arr, reaches mode c (pc+19)%nat t ->
    active_frame w md os a inner s (at_inst f (after_poll st t) locals cs b ins j m fuel) t -> BufferedFrame.intact c inner t -> FixedSender.backed c t ->
    retained_on w md c l t K' ro arr -> demands w md K' m ro t (lc_frame l) (get_reg S64 RBP t) [] ->
    suspended_demands w md c l t K' ro -> mapped_slots w (call_machine c) K' m t -> lock_state w (bytes t) (tls (call_machine c)) = released ->
    (local_roots w md c l t K' ro /\ SelectLocalState.live w md c l t) ->
    K' base -> arr base <> 0 -> contents s t aux = arr base -> same_slots pm s u t ->
    (forall d, slot_ok rc s u d -> slot (rc_cx rc) KAux <> Some d ->
      slot_ok rc s t d /\ contents s t d = contents s u d) ->
    run (cut (pc+19)%nat) l (pc+19)%nat t) -> run false l pc u.
Proof.
  intros code cut l pm run Site State Intact Back Heap Live Wait Scanned Free Excluded Alive Heads Dest C Slot Ok Apart Form Labels Reach Here Inside Done.
  pose proof (site_ready_by _ _ _ _ _ _ _ _ _ _ _ Site) as Ready.
  pose proof (site_plan_by _ _ _ _ _ _ _ _ _ _ _ Site) as Plan. pose proof (site_context_by _ _ _ _ _ _ _ _ _ _ _ Site) as Ctx.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  assert (Transport : forall t, FixedSender.backed c t -> forall d, slot_ok rc s u d -> slot_ok rc s t d).
  { intros t Map. exact (proj2 (frame_mapping inner s u t rc (BufferedPins.backing_access _ _ _ _ Ready _ Back) (BufferedPins.backing_access _ _ _ _ Ready _ Map) High Limit Thread Area)). }
  assert (Pending : pending_store a w md c inner s l base ro K arrays u).
  { destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & A & Body).
    rewrite (proj1 (body_frame _ _ _ _ _ Body)) in Live,Dest. constructor; try assumption.
    - eapply normalize with (st:=st); [exact Ready|exact State|reflexivity].
    - split; [exact Excluded|]. split; [exact Alive|discriminate]. }
  pose proof (pending_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ Pending Plan Ctx) as Before.
  cbn [flat_map] in Here. rewrite app_nil_r in Here. destruct (placed_split _ _ _ _ Here) as [Ensure Barrier].
  rewrite ensure_length in Barrier.
  eapply ensure_array_by; [exact Site|exact Pending|exact C|exact Labels|exact Reach|exact Ensure|intros; apply Inside; lia|].
  intros y J arr At Mid Words D NZ Lines.
  pose proof (Transport y (mapped_stack _ _ _ _ _ _ _ _ _ _ _ _ Mid) aux Ok) as Safe.
  pose proof (pending_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mid Plan Ctx) as Body.
  set (z := set_bytes (write_at S64 (bytes y) (at_slot s aux) (get_reg S64 RDX y)) y).
  destruct (save_aux a w md c inner s l base ro J arr y pl rc aux (get_reg S64 RDX y) Ready Mid Plan Ctx Safe Apart
    (site_valid_by _ _ _ _ _ _ _ _ _ _ _ Site) (site_function_by _ _ _ _ _ _ _ _ _ _ _ Site)
    (SelectRuntime.linked_origins _ _ (site_honest_by _ _ _ _ _ _ _ _ _ _ _ Site)) Slot
    (SelectAuxPrivate.keep_headers _ _ _ _ _ _ Heads Area (fun d Good _ _ => Words d (slot_range _ _ _ _ Good))))
    as (Saved & Slots & Value).
  change (contents s z aux = wrap S64 (get_reg S64 RDX y)) in Value. rewrite wrap_small in Value by apply get_reg_range.
  unfold slot_store,with_slot in Lines. rewrite Slot in Lines.
  pose proof (loan_bounds _ _ _ _ _ Ready (bounds_at _ _ _ _ _ _ _ _ State)) as Loan.
  eapply move_next_by; [|exact (save_slot a (PacketTransfer.physical c) (layout_of md) l s Loan rc y aux "rdx" RDX
    eq_refl Safe (proj1 (body_frame _ _ _ _ _ Body)))|exact At|exact Lines|].
  { intros x [<-|[]] t. apply ordinary_here. discriminate. }
  rewrite Inside by lia. replace (S (pc+9)) with (pc+10)%nat by lia. intro Next.
  assert (Lower : lower_form rc s z v).
  { destruct v; try exact Form. destruct Form as (d & Key & Read). exists d. split; [exact Key|].
    exact (Transport z (mapped_stack _ _ _ _ _ _ _ _ _ _ _ _ Saved) d Read). }
  eapply lower_barrier_by; [exact Site|exact Saved|exact Lower|exact Labels|exact Next|exact Barrier|intros; apply Inside; lia|].
  replace (pc+10+9)%nat with (pc+19)%nat by lia. intros t K' Finish Final Kept.
  pose proof (pending_body _ _ _ _ _ _ _ _ _ _ _ _ _ _ Final Plan Ctx) as End.
  destruct Final as [Active Keep M Ret Roots Older Rows Released Base [Private [Installed _]]].
  apply (Done t K' arr Finish Active Keep M Ret); [now rewrite (proj1 (body_frame _ _ _ _ _ End))|exact Older|exact Rows|exact Released|exact (conj Private Installed)|
    exact (Base K' Roots)|exact NZ| | |].
  - rewrite (Kept aux (slot_range _ _ _ _ Ok)). exact (eq_trans Value D).
  - intros n k d Member Occ. pose proof (proj1 (proj2 (body_homes _ _ _ _ _ Before n k _ Member Occ))) as Bound.
    rewrite (Kept d Bound),(Slots n k d Member Occ). exact (Words d Bound).
  - intros d Safe' Ne. split; [now apply Transport|]. pose proof (slot_range _ _ _ _ Safe') as Bound.
    rewrite (Kept d Bound). unfold z. rewrite spill_other; [exact (Words d Bound)|congruence|
      exact (slot_align _ _ _ _ Safe')|exact (slot_align _ _ _ _ Ok)].
Qed.
