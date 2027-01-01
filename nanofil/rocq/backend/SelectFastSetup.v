(** A pointer call saves the function address before loading the
    arguments. The scratch slot belongs to the caller's frame and
    holds neither a temporary nor a collector root. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64ProcedureLoop Amd64StaticUsesLines Amd64AuditCompiler Amd64File Located LocatedAllocation Gimso
  SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectPacket SelectALU SelectSpill
  SelectFootprint SelectFastGuard SelectAccessStep SelectDriver SelectInv SelectFlow SelectLiveness SelectAuxSlot.
From Backend Require SelectCarry SelectStoreState SelectRuntime SelectRetained RootDemand.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition guard_lines rc p := rflight_load rc (Tmp p) ++ function_check (special_label (rc_cx rc) "notfn")
  ++ slot_store (rc_cx rc) "rcx" KAux.

Lemma guard {rt code} (a : addresses rt code) c lo l rc u p n base d :
  let s := call_machine c in
  exit_area rc s u -> get_reg S64 RBP u = stack s - 8 -> pair_input rc s u (Tmp p) base base ->
  function_header u base -> symbol_address rt (function_object_symbol (name_text n)) = Some (base-16) ->
  slot (rc_cx rc) KAux = Some d -> slot_ok rc s u d ->
  trace a c lo l (guard_lines rc p) u (fun t => exists v, unchanged u v RAX /\ get_reg S64 RCX v = base /\
    t = set_bytes (write_at S64 (bytes v) (at_slot s d) base) v).
Proof.
  intros s Area BP Pair Header Link Slot Safe.
  pose proof (proj1 Header) as Range.
  assert (Fits : wrap S64 base = base) by (apply wrap_small; change (0 <= base < 2^64); lia).
  set (v := set_reg S64 RAX base u). set (z := set_reg S64 RCX base v).
  pose proof (load_arg a c lo l rc u Area BP u ("a",RAX) false (Tmp p) base
    (or_intror (or_introl eq_refl)) ltac:(repeat split; reflexivity) (proj1 Pair)) as Address.
  cbn [width] in Address. rewrite Fits in Address.
  pose proof (load_lower a c lo l rc u Area BP v ("c",RCX) (Tmp p) base base
    (or_intror (or_intror (or_intror (or_introl eq_refl))))
    ltac:(repeat split; try reflexivity; intros g; destruct g; reflexivity) Pair) as Lower.
  unfold guard_lines,rflight_load. rewrite <- app_assoc.
  eapply trace_app with (mid:=fun t => t = v); [eapply trace_move; [exact Address|reflexivity]|]. intros t ->.
  eapply trace_app with (mid:=fun t => t = z); [eapply trace_move; [exact Lower|reflexivity]|]. intros t ->.
  eapply trace_app; [eapply check_function with (u:=z) (b:=base); [exact Header|exact Link| |]|].
  - unfold z,v. rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity. exact Fits.
  - unfold z. rewrite get_set_reg_same by reflexivity. exact Fits.
  - intros t [Same C]. destruct Same as (Bytes & Map & G).
    unfold slot_store,with_slot. rewrite Slot.
    pose proof (save_slot a c lo l s ltac:(split; [apply Z.le_refl|reflexivity]) rc t d "rcx" RCX eq_refl
      (SelectCarry.slot_still rc s u t d Map Safe) ltac:(rewrite G; [exact BP|now left|discriminate])) as Save.
    rewrite C in Save. eapply trace_move; [exact Save|]. exists t. split; [|now split].
    split; [exact Bytes|]. split; [exact Map|]. intros r Obs Diff. rewrite G by assumption.
    destruct Obs as [->|[->|[g ->]]]; [reflexivity|reflexivity|destruct g; reflexivity].
Qed.

(** The processor saves the function address in a stack slot. We
    show that this slot holds no pointer the collector still needs. *)
Lemma saved_guard_body w md os {rt} (a : addresses rt (output_lines os)) ge c s l next u v pl rc d base :
  let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let t := set_bytes (write_at S64 (bytes v) (at_slot s d) base) v in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> body_history md l -> active_frame w md os a c s l u ->
  backed c u -> SelectRetained.resident w md c l u -> local_path ge (layout_of md) [] l next ->
  lc_mem next = lc_mem l -> lc_callers next = lc_callers l -> lf_fn (lc_frame next) = f ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  only_ghosts (lf_store (lc_frame l)) (lf_store (lc_frame next)) ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body pm rc s (lf_store (lc_frame l)) u -> aux_slot rc pm d = true -> unchanged u v RAX ->
  SelectRuntime.origin_links w rt -> slot (rc_cx rc) KAux = Some d -> SelectLocalState.live w md c l u ->
  pending_locals next = pending_locals l ->
  active_frame w md os a c s next t /\ backed c t /\ SelectRetained.resident w md c next t /\
  SelectLocalState.live w md c next t /\ contents s t d = wrap S64 base.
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
  split; [exact (keep_frame _ _ _ _ _ _ _ _ _ _ Ready State Active Effect)|].
  split; [intros x H; change (mapped v x = mapped (call_machine c) x); rewrite Map; now apply Back|].
  assert (Words : SelectLocalKeep.local_words rc (allocated_placement f pl rc) s u t).
  { intros i Safe _ Away.
    unfold t. rewrite (spill_other s v d base i ltac:(congruence) (slot_align _ _ _ _ Safe) (slot_align _ _ _ _ Slot)).
    unfold contents. now rewrite Bytes. }
  split.
  2: { split; [|apply read_write_at_same].
       refine (SelectLocalState.carry w md c l u next t s Alive Fn CS Locals First Last Pending ltac:(now rewrite Mem)
         (proj1 (body_frame _ _ _ _ _ Body)) (proj1 Frame) _).
       intros p q g Lower Alloc x n Test. change (Abi.lower_function sy f = Some p) in Lower. rewrite Plan in Lower. injection Lower as <-.
       change (allocated_context sy f pl = Some q) in Alloc. rewrite Ctx in Alloc. injection Alloc as <-.
       rewrite Mem. exact (SelectLocalKeep.kept_binding _ _ _ _ _ _ _ _ _ _ Test (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Words). }
  eapply private_roots_except_aux_member; [exact Ready|exact State|exact Active|exact Roots|exact Effect|exact Locals|exact First|exact Last|
    exact Origins|exact (conj V (conj Plain (conj Reads Env)))| |exact Alive| | |].
  { destruct Path as (state & Link & _). inversion Link; subst. assumption. }
  { intros p q g Lower Alloc. change (Abi.lower_function sy f = Some p) in Lower. rewrite Plan in Lower. injection Lower as <-.
    change (allocated_context sy f pl = Some q) in Alloc. rewrite Ctx in Alloc. now injection Alloc as <-. }
  { intros K ro p q g Lower Alloc Meta _ _ i Al Away Old.
    change (Abi.lower_function sy f = Some p) in Lower. rewrite Plan in Lower. injection Lower as <-.
    change (allocated_context sy f pl = Some q) in Alloc. rewrite Ctx in Alloc. injection Alloc as <-.
    assert (Ne : i <> d) by (intros ->; now apply (Away KAux (or_introl eq_refl))).
    eapply SelectMapKeep.classified_more with (K:=K) (m:=lc_mem l); [exact Meta| |auto|].
    - intros x obj Keep At. split; [exact Keep|now exists obj].
    - unfold t. rewrite (spill_other s v d base i Ne Al (slot_align _ _ _ _ Slot)).
      unfold contents. now rewrite Bytes. }
  intros K ro Meta Old.
  assert (Before : SelectRep.active md s next u) by (exists pl,rc; rewrite Fn; auto).
  destruct (RootDemand.local_demands_body _ _ _ _ _ _ _ _ K ro [] V Plain Reads Env Path Steps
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

(** Ordinary calls supply the same live names through their execution
    from the start of the function. *)
Lemma saved_guard w md os {rt} (a : addresses rt (output_lines os)) ge c s l next u v pl rc d base :
  let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let t := set_bytes (write_at S64 (bytes v) (at_slot s d) base) v in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> active_frame w md os a c s l u ->
  backed c u -> SelectRetained.resident w md c l u -> local_path ge (layout_of md) [] l next ->
  lc_mem next = lc_mem l -> lc_callers next = lc_callers l -> lf_fn (lc_frame next) = f ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  only_ghosts (lf_store (lc_frame l)) (lf_store (lc_frame next)) ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body pm rc s (lf_store (lc_frame l)) u -> aux_slot rc pm d = true -> unchanged u v RAX ->
  SelectRuntime.origin_links w rt -> slot (rc_cx rc) KAux = Some d -> SelectLocalState.live w md c l u ->
  pending_locals next = pending_locals l ->
  active_frame w md os a c s next t /\ backed c t /\ SelectRetained.resident w md c next t /\
  SelectLocalState.live w md c next t /\ contents s t d = wrap S64 base.
Proof.
  intros f sy pm t V Plain Reads Env Ready Path.
  exact (saved_guard_body w md os a ge c s l next u v pl rc d base V Plain Reads Env Ready
    (reached_body md ge c l V Plain Reads Env (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Path)).
Qed.
