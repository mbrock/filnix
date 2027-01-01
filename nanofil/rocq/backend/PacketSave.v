(** A pointer call saves the function address before loading the
    arguments. The scratch slot belongs to the caller's frame and
    holds neither a temporary nor a collector root. *)

From Backend Require BufferedBase BufferedFrame FixedSender RootRecovery RootDemand RootPush.
From Backend Require Import SelectStack SelectMapLocal SelectCall.
From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64ProcedureLoop Amd64StaticUsesLines Amd64AuditCompiler Amd64File Located LocatedAllocation Gimso
  SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectPacket SelectALU SelectSpill
  SelectFootprint SelectFastGuard SelectAccessStep SelectDriver SelectInv SelectFlow SelectLiveness SelectAuxSlot.
From Backend Require SelectCarry SelectStoreState SelectRuntime SelectRetained.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma saved_guard w md os {rt} (a : addresses rt (output_lines os)) ge c inner s l next u v pl rc d base :
  let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let t := set_bytes (write_at S64 (bytes v) (at_slot s d) base) v in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  BufferedBase.setup w md c inner -> reached md ge c l -> active_frame w md os a inner s l u ->
  FixedSender.backed c u -> SelectRetained.resident w md c l u -> local_path ge (layout_of md) [] l next ->
  lc_mem next = lc_mem l -> lc_callers next = lc_callers l -> lf_fn (lc_frame next) = f ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  only_ghosts (lf_store (lc_frame l)) (lf_store (lc_frame next)) ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body pm rc s (lf_store (lc_frame l)) u -> aux_slot rc pm d = true -> unchanged u v RAX ->
  SelectRuntime.origin_links w rt -> slot (rc_cx rc) KAux = Some d -> SelectLocalState.live w md c l u ->
  pending_locals next = pending_locals l ->
  active_frame w md os a inner s next t /\ FixedSender.backed c t /\ SelectRetained.resident w md c next t /\
  SelectLocalState.live w md c next t /\ local_bytes s u t /\ contents s t d = wrap S64 base.
Proof.
  intros f sy pm t V Plain Reads Env Ready Path State Back Roots Steps Mem CS Fn Locals First Last Ghost Plan Ctx Body Aux Same Origins Key Alive Pending.
  pose proof (ghost_body _ _ _ _ _ _ Ghost Body) as Mid.
  pose proof (preserve_body _ _ _ _ _ _ Same Mid) as [Homes Frame].
  destruct Same as (Bytes & Map & _).
  destruct (aux_slot_ok _ _ _ _ _ Aux (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)) as [Slot Free].
  assert (Slots : SelectStoreState.same_slots pm s u t).
  { intros n k e M O. unfold t. rewrite (spill_other s v d base e); [unfold contents; now rewrite Bytes| | |].
    - intros ->. exact (Free n k M O).
    - exact (proj1 (proj2 (proj2 (Homes n k _ M O)))).
    - exact (slot_align _ _ _ _ Slot). }
  assert (Active : SelectRep.active md s next t).
  { exists pl,rc. rewrite Fn. split; [exact Plan|]. split; [exact Ctx|]. constructor.
    - intros n k h M O. specialize (Homes _ _ _ M O). destruct h as [r|e|]; try exact Homes.
      rewrite (Slots n k e M O). unfold contents in Homes |- *. now rewrite Bytes in Homes.
    - apply frame_store; [exact Frame|exact (slot_clear _ _ _ _ Slot)]. }
  assert (Effect : private_effect s l u next t).
  { split; [exact Mem|]. split; [exact CS|]. split; [exact (proj1 Ghost)|]. split; [exact Map|]. split; [exact Fn|].
    intros x Away. change (write_at S64 (bytes v) (at_slot s d) base x = bytes u x). rewrite Bytes.
    exact (private_slot _ _ _ _ base Slot (body_frame _ _ _ _ _ Body) x Away). }
  destruct Effect as (_ & _ & _ & Pages & _ & Local).
  assert (After : active_frame w md os a inner s next t).
  { destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
    destruct (BufferedBase.limits _ _ _ (BufferedBase.public _ _ _ _ Ready)) as (_ & Apart & _).
    destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & TLS).
    destruct (BufferedBase.private_root _ _ _ _ Ready) as (Below & _ & Thread & Limit & Top & _).
    eapply keep_frame_metadata; [|lia|exact State|exact Active|exact CS|exact Pages|exact Fn|exact Local].
    apply (SelectRetained.private_metadata_by _ _ _ _ _ (BufferedBase.preserve _ _ _ (BufferedBase.public _ _ _ _ Ready))).
    exact (outer_change c s u t ltac:(unfold within;lia) Pages Local). }
  split; [exact After|].
  split; [intros x H; change (mapped v x = mapped (call_machine c) x); rewrite Map; now apply Back|].
  assert (Words : SelectLocalKeep.local_words rc (allocated_placement f pl rc) s u t).
  { intros i Safe _ Away.
    unfold t. rewrite (spill_other s v d base i ltac:(congruence) (slot_align _ _ _ _ Safe) (slot_align _ _ _ _ Slot)).
    unfold contents. now rewrite Bytes. }
  split.
  2: { split; [|split; [exact Local|apply read_write_at_same]].
       refine (SelectLocalState.carry w md c l u next t s Alive Fn CS Locals First Last Pending ltac:(now rewrite Mem)
         (proj1 (body_frame _ _ _ _ _ Body)) (proj1 Frame) _).
       intros p q g Lower Alloc x n Test. change (Abi.lower_function sy f = Some p) in Lower. rewrite Plan in Lower. injection Lower as <-.
       change (allocated_context sy f pl = Some q) in Alloc. rewrite Ctx in Alloc. injection Alloc as <-.
       rewrite Mem. exact (SelectLocalKeep.kept_binding _ _ _ _ _ _ _ _ _ _ Test (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Words). }
  pose proof (BufferedBase.public _ _ _ _ Ready) as Public.
  pose proof (BufferedBase.member _ _ _ Public) as Member.
  pose proof (BufferedBase.preserve _ _ _ Public) as Preserve.
  pose proof (proj1 (RootPush.reached_ready _ _ _ _ V Plain Reads Env Member Path)) as Inside.
  destruct (BufferedBase.private_root _ _ _ _ Ready) as (Below & _ & Thread & Limit & Top & _).
  assert (Wide : within c s) by (destruct (bounds_at _ _ _ _ _ _ _ _ State); unfold within; lia).
  eapply RootRecovery.change_roots; [exact Preserve|exact Roots|exact Mem|exact Pages|exact (outer_change _ _ _ _ Wide Pages Local)|exact Fn|exact Locals| |].
  { intros K ro Meta Homes0.
    refine (SelectLocalHomes.keep_homes _ _ _ _ _ _ _ _ _ _ _ s (proj1 (body_frame _ _ _ _ _ Body))
      (SelectLocalState.active_base _ _ _ _ Active) Homes0 Fn Locals _ _ _).
    - intros p q Lower Alloc _. change (Abi.lower_function sy f = Some p) in Lower. rewrite Plan in Lower. injection Lower as <-.
      change (allocated_context sy f pl = Some q) in Alloc. rewrite Ctx in Alloc. injection Alloc as <-.
      exact (conj (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Words).
    - intros. now rewrite Mem.
    - intros lw cap Old. rewrite Mem. eapply SelectRetained.home_change; [exact Old|reflexivity|auto|auto|auto|exact Meta]. }
  intros K ro Meta [Active0 Forward0] Waiting Init Scan.
  destruct (in_body w md c l u K ro First) as [A B]. destruct (in_body w md c next t K ro Last) as [C D].
  split.
  { refine (local_map_by w md os a c inner s next u t u pl rc K (Z.lt_le_incl _ _ Below) Thread (links _ _ _ _ _ _ _ _ State) Preserve Origins V
      _ _ _ After (body_frame _ _ _ _ _ Body) eq_refl Local Pages Init Meta _ _ _).
    - now rewrite Fn.
    - now rewrite Fn.
    - now rewrite Fn.
    - rewrite Fn,Mem. eapply SelectAuxPrivate.private_arrays; [exact V|exact Inside|exact Plan|exact Ctx|exact Meta|exact Pages| |exact (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)|exact Words].
      eapply SelectAuxPrivate.live_headers; [exact Alive|exact (here _ _ _ _ _ _ _ _ State)|exact First|exact Plan|exact Ctx].
    - rewrite Mem. intros i _ Al Away Old.
    assert (Ne : i <> d) by (intros ->; now apply (Away KAux (or_introl eq_refl))).
    eapply SelectMapKeep.classified_more with (K:=K) (m:=lc_mem l); [exact Meta| |auto|].
      + intros x obj Keep At. split; [exact Keep|now exists obj].
      + unfold t. rewrite (spill_other s v d base i Ne Al (slot_align _ _ _ _ Slot)).
      unfold contents. now rewrite Bytes.
    - now rewrite Mem. }
  split.
  2: { apply D. apply B in Waiting.
       destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
       assert (Same : forall cfg z, SelectRetained.suspended_demands w md c cfg z K ro <-> SelectRetained.suspended_demands w md inner cfg z K ro).
       { intros. unfold SelectRetained.suspended_demands. cbn zeta.
         assert (Head : top_link (call_machine inner) (call_machine inner) = top_link (call_machine c) (call_machine c)) by (unfold top_link in *; now rewrite Thread).
         rewrite Head. unfold top_link. now rewrite Thread. }
       apply Same. apply Same in Waiting.
       eapply local_callers; [exact Chain|exact Count| |exact (here _ _ _ _ _ _ _ _ State)|exact Active|exact CS|now rewrite Mem|rewrite Mem; apply SelectRetained.same_rows|exact Local|exact Meta|exact Waiting].
       eapply higher_chain; [exact Chain|]. intros. apply Local. lia. }
  assert (Old := conj (proj1 A Active0) Forward0).
  enough (Result : SelectRetained.body_demands w md next t K ro) by exact (conj (proj2 C (proj1 Result)) (proj2 Result)).
  assert (Before : SelectRep.active md s next u) by (exists pl,rc; rewrite Fn; auto).
  destruct (RootDemand.local_demands_member _ _ _ _ _ _ _ _ _ K ro [] V Plain Reads Env Member Path Steps
    (fixed_slots _ _ _ _ _ _ eq_refl) (here _ _ _ _ _ _ _ _ State) Before ltac:(intros; now split) Mem Old) as [Live Forward].
  split.
  2: { split; [|exact (proj2 Forward)]. intros p q ptr Win off Low.
       pose proof (proj1 Forward _ _ _ Win off Low) as Root. cbn zeta in Root |- *.
       assert (BP : get_reg S64 RBP t = stack s - 8) by exact (proj1 Frame).
       rewrite (proj1 (body_frame _ _ _ _ _ Mid)) in Root. rewrite BP.
       pose proof (proj1 (proj2 Win)) as Class. rewrite Fn in Low,Class.
       rewrite <- (LocatedNeed.allocated_inventory sy f) in Class.
       pose proof (Slots p P off Class (or_intror (conj eq_refl (eq_sym Low)))) as Eq.
       unfold contents,at_slot in Eq. rewrite Eq. exact Root. }
  rewrite (proj1 (body_frame _ _ _ _ _ Mid)) in Live.
  change (SelectRetained.demands w md K (lc_mem next) ro t (lc_frame next) (get_reg S64 RBP v) []). rewrite (proj1 Frame).
  eapply SelectStoreState.slot_demands with (u:=u); [rewrite Fn; exact Slots|exact Meta|exact Live].
Qed.
