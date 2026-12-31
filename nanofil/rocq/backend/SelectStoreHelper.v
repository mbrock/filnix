(** How does the collector find a pointer while the program stores it?
    The program may need the runtime to allocate space for the pointer's
    lower bound and then tell the collector about the new reference.
    Both calls use the same stack slots to keep the pointer alive. *)

From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64Barrier Amd64Ensure Amd64File Amd64AuditCompiler Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectGetter SelectHelper SelectCold SelectCopy
  SelectGetterFrame SelectFile SelectCollect SelectMap SelectMapHelper.
From Backend Require SelectPollFrame SelectTrace SelectSuspended.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition frame_helper name := name = ensure_helper \/ name = barrier_helper \/ name = "filc_allocate" \/ name = "filc_allocate_with_alignment".

Lemma store_intact w c v t name : frame_helper name \/
  (name = "filc_prepare_to_return_with_data" /\ inline_space c /\ limit (call_machine c) <= stack v) ->
  tls v = tls (call_machine c) -> stack v <= top v -> top v <> 0 ->
  borrowed_storage w c name v t -> thread_call 0 None v t ->
  intact w c v t /\ word_at t (top v+8) = word_at v (top v+8).
Proof.
  intros Kind Thread Low NZ (Map & Stack & _ & _ & Meta & Frames & Limit & _) (Conv & Head).
  pose proof (SelectAuxGetter.helper_arrays _ _ _ _ _ Frames Thread) as Aux.
  apply proj1 in Frames. rewrite <- Thread in Frames. fold (top v) in Frames.
  assert (Saved : hole_at w name v = None) by (destruct Kind as [[->|[->|[->| ->]]]|[-> _]]; reflexivity).
  split.
  - constructor.
    + exact (registers_kept _ _ _ _ Conv).
    + unfold top_link. rewrite <- Thread. exact Head.
    + exact Limit.
    + intros origin Bounds p o Link. destruct (Frames _ _ _ Link (proj1 (Bounds _ _ Link))) as [[Next _] [Origin _]].
      split; [exact Next|]. intro Other. exact (proj1 (Origin (or_introl Other))).
    + exact Map.
    + intros x [L High] Away Above _. apply Stack; [exact L|exact Away|].
      destruct Kind as [[->|[->|[->| ->]]]|[-> [[_ Space] Room]]];
        try solve [change (stack v + 0 <= x /\ True /\ True); intuition lia].
      change (stack v + 0 <= x /\ True /\ ~ cc_at (tls v) x). rewrite Thread.
      split; [lia|]. split; [exact I|]. intro Inside. apply (proj2 (Space x Inside)). unfold stack_slack. lia.
    + exact Meta.
    + intros origin Bounds p o Link. destruct (Frames _ _ _ Link (proj1 (Bounds _ _ Link))) as [Next [Origin Row]].
      split; [exact Next|]. split; [intros Ne; apply Origin; now left|exact Row].
    + exact Aux.
  - destruct (Frames _ _ _ (current v (top v) 0 NZ) Low) as [_ [Origin _]].
    apply Origin. right. rewrite Saved. discriminate.
Qed.

Lemma store_retained w md c l v t name K ro arrays arr rt :
  (name = ensure_helper \/ name = barrier_helper) \/ name = "filc_prepare_to_return_with_data" ->
  SelectRuntime.ready w md c -> honest w rt -> checked_input w name v -> call_helper rt name v = Some t -> helper_prefix c v ->
  retained_on w md c l v K ro arrays -> borrows w c name v -> borrowed_storage w c name v t ->
  represents_memory w t (lc_mem l) -> keeps_heap w K (loans w name v) v t (lc_mem l) ro arrays K (lc_mem l) ro arr ->
  retained_on w md c l t K ro arr /\ lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c)).
Proof.
  intros Kind Ready H Valid Call Prefix [_ Lock Apart Private Data Meta Shadows Initial Held Hidden] Loan
    (_ & _ & Locks & Same & Saved & _ & _ & Caches) Hist (_ & Rules & Protect & Space & Stable).
  destruct (Locks Lock Apart) as [Lock' Apart']. split.
  - constructor; try assumption.
    + now apply (Stable c Loan).
    + apply (cache_unchanged _ _ _ _ v t Data). destruct Kind as [[->| ->]| ->]; exact Caches.
    + exact (Protect c Loan Meta).
    + exact (Rules c Loan Shadows).
    + eapply keep_metadata; eassumption.
    + eapply held_helper with (name:=name); [exact Ready|exact H|exact Valid|exact Loan|exact Call|exact Prefix|eassumption|exact Held|apply (Space c Loan)|auto|].
      intros lw cap Meta' Lower. eapply home_change; [exact Lower|reflexivity|auto|auto|exact Meta'].
  - apply Same. destruct Kind as [[->| ->]| ->]; intros [Bad|[Bad|[Bad|[]]]]; discriminate.
Qed.

(** Both allocation and pointer stores can trigger collection. We trace
    the current frame before the call and recover its slots on return.
    Each helper supplies its own proof about the heap it returns. *)
Theorem framed_call_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c ge (mode : routing a) rep pc u
    w md K ro arrays s f original st locals cs b ins j m fuel pl rc name :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f original locals cs b ins j m fuel in let curr := at_inst f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge (layout_of md) (cuts os md) rep c in
  validated md -> plain_module md -> no_dropped_reads md -> compiles_to_amd64 md (output_lines os) ->
  honest w rt -> SelectRuntime.ready w md c -> returns_outside a c /\ services mode w md c ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a c s curr u -> backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> tls u = tls s -> frame_helper name ->
  (forall why, allowed_stop w name u why -> finished result ge (layout_of md) c l (RuntimeStop name why) u) ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some (ins0 "call" [plt name]) ->
  (forall t (K' : tracked), let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
    valid_call w name u -> borrows w c name u -> call_helper rt name u = Some t ->
    borrowed_storage w c name u t -> helper_prefix c u -> reaches mode c (S pc) t ->
    (forall d, K' d -> K d) -> retained_on w md c l u K' ro arrays -> rooted w K' u (word_at u (top u+8)) m ->
    demands w md K' m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
    (SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> local_roots w md c l u K' ro) ->
    (thread_call 0 None u t -> backed c t /\ active_frame w md os a c s next t /\
      suspended_demands w md c next t K' ro /\ demands w md K' m ro t (lc_frame l) (get_reg S64 RBP t) [] /\
      mapped_slots w outer K' m t) ->
    run (cuts os md (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros outer sy pm l curr run Valid Plain Reads Built H Ready Out Fn Plan Ctx Check State Map Heap Live Wait Scanned TLS Kind Stops Reach Line Done.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  pose proof (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents Wait) as All.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  change (Abi.lower_function sy f = Some pl') in P. change (allocated_context sy f pl' = Some rc') in C.
  rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (SelectPollFrame.slow_frame w md c pm rc s st u Ready Check Area Body High Limit Thread
    (entry_aligned _ _ _ _ _ _ _ _ State) TLS) as (Range & Align & Protect & NZ & _ & _ & End & Sep & _).
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Check; rewrite !andb_true_iff in Check; tauto).
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (Low : stack u <= top u).
  { rewrite (proj1 (previous _ _ _ Frame Framed TLS)), (proj1 (proj2 Frame)).
    pose proof (proj1 (exit_link _ _ _ Area Framed)). unfold frame_link,at_slot. lia. }
  destruct (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed) as (which & Either & Symbol).
  rewrite <- (proj1 (previous _ _ _ Frame Framed TLS)) in Symbol.
  set (small := plain (fun x => K x /\ traced w K u (word_at u (top u+8)) m x)).
  assert (Current : retained_on w md c curr u K ro arrays) by (destruct Heap; constructor; assumption).
  destruct (collect_frame w md rt c curr s u ls _ which pl rc K ro arrays original Valid Plain Reads Ready H Map Chain Parents
    ltac:(lia) TLS NZ Fn Plan Ctx Framed Body Either Symbol Current Live (proj2 (proj2 Scanned)) All) as (Kept & Roots & Now & Older).
  assert (Before : retained_on w md c l u small ro arrays) by (destruct Kept; constructor; assumption).
  eapply (helper_line_by w md a mode ge _ _ rep c l pc u name); [exact Ready|exact H|exact Built|exact Out|exact Reach|exact Line| |destruct Kind as [->|[->|[->| ->]]]; discriminate| | |exact (history_at _ _ _ _ _ _ _ _ Heap)|exact (locks_at _ _ _ _ _ _ _ _ Heap)|destruct Kind as [->|[->|[->| ->]]]; intros Bad; discriminate| |].
  - destruct Kind as [->|[->|[->| ->]]]; reflexivity.
  - destruct Kind as [->|[->|[->| ->]]]; unfold reporter; simpl; intuition discriminate.
  - split; [destruct Kind as [->|[->|[->| ->]]]; change (limit (call_machine c) <= stack u <= stack (call_machine c)); lia|].
    split; [exact Align|]. split; [left; exact (eq_trans TLS Thread)|]. right. right.
    destruct Kind as [->|[->|[->| ->]]]; unfold site_helpers; simpl; tauto.
  - exact Stops.
  - intros t ValidCall Loan Call Storage At.
    assert (Prefix : helper_prefix c u).
    { eapply active_prefix; [exact Chain|exact Frame|exact Framed|exact (eq_trans TLS Thread)| |exact NZ|]; lia. }
    pose proof (SelectRuntime.linked_origins _ _ H) as Origins.
    pose proof (collect_map w md os rt a c s curr u u K ro arrays pl rc which _ Valid Ready Origins Map Fn Plan Ctx Framed State Current Scanned
      ltac:(unfold top_link; rewrite <- Thread,<- TLS; reflexivity) eq_refl eq_refl Either Symbol) as [Small Trace].
    exists l. split; [apply rt_refl|]. apply (Done t small ValidCall Loan Call Storage Prefix At (fun _ P => proj1 P) Before Roots Now
      (Trace ltac:(discriminate))). intro Conv.
    destruct (store_intact _ _ _ _ _ (or_introl Kind) (eq_trans TLS Thread) Low NZ Storage Conv) as [Keep Origin].
    exact (returned w md os rt a c s f st locals cs b ins j m fuel u t pl rc ls small ro small ro original arrays Valid Ready Origins Fn Kept Small State Map Chain Parents
      Plan Ctx Framed Body Protect NZ Low ltac:(lia) (proj1 Range) Sep Keep (or_introl Origin)
      (proj1 (proj2 (proj2 (proj2 (proj2 Storage))))) ltac:(split; auto) Now Older).
Qed.

(** The first helper returns the new address in RAX. The second
    leaves the address in the frame slot where the processor saved it.
    We retain the destination across both calls by tracing its lower. *)
Theorem store_call_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c ge (mode : routing a) rep pc u
    w md K ro arrays s f original st locals cs b ins j m fuel pl rc name base obj :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f original locals cs b ins j m fuel in let curr := at_inst f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge (layout_of md) (cuts os md) rep c in
  validated md -> plain_module md -> no_dropped_reads md -> compiles_to_amd64 md (output_lines os) ->
  honest w rt -> SelectRuntime.ready w md c -> returns_outside a c /\ services mode w md c ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a c s curr u -> backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> lock_state w (bytes u) (tls outer) = released -> tls u = tls s ->
  object_region base (m_regions m) = Some obj -> r_life obj = Live ->
  (forall (K' : tracked), demands w md K' m ro u (lc_frame l) (get_reg S64 RBP u) [] -> K' base) ->
  (name = ensure_helper /\ reg64_at u RSI + 16 = addr base \/ name = barrier_helper) ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some (ins0 "call" [plt name]) ->
  (forall t (K' : tracked) arr, let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
    reaches mode c (S pc) t -> borrowed_storage w c name u t -> (forall d, K' d -> K d) -> K' base ->
    (SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> local_roots w md c l u K' ro) ->
    (name = ensure_helper -> arr base = reg64_at t RAX /\ arr base <> 0) ->
    (name = barrier_helper -> arr = arrays) -> backed c t -> active_frame w md os a c s next t ->
    retained_on w md c l t K' ro arr -> demands w md K' m ro t (lc_frame l) (get_reg S64 RBP t) [] ->
    suspended_demands w md c l t K' ro -> mapped_slots w outer K' m t -> lock_state w (bytes t) (tls outer) = released ->
    run (cuts os md (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros outer sy pm l curr run Valid Plain Reads Built H Ready Out Fn Plan Ctx Check State Map Heap Live Wait Scanned Free TLS Found Life Dest Args Reach Line Done.
  assert (Kind : name = ensure_helper \/ name = barrier_helper) by tauto.
  refine (framed_call_by a c ge mode rep pc u w md K ro arrays s f original st locals cs b ins j m fuel pl rc name
    Valid Plain Reads Built H Ready Out Fn Plan Ctx Check State Map Heap Live Wait Scanned TLS _ _ Reach Line _).
  - unfold frame_helper. tauto.
  - intros why Stop. destruct Kind as [->| ->]; [change (why = Exhausted) in Stop; subst why; now left|contradiction].
  - intros t small next ValidCall Loan Call Storage Prefix At Subset Before Roots Now Trace Recover.
    assert (Member : small base) by exact (Dest _ Now).
    pose proof (history_at _ _ _ _ _ _ _ _ Before) as Hist. pose proof (retained_heap _ _ _ _ _ _ _ _ Before) as Objects.
    assert (Effect : exists arr, thread_call 0 None u t /\ represents_memory w t m /\
      keeps_heap w small (loans w name u) u t m ro arrays small m ro arr /\
      (name = ensure_helper -> arr base = reg64_at t RAX /\ arr base <> 0) /\ (name = barrier_helper -> arr = arrays)).
    { destruct Args as [[-> Arg]| ->].
      - destruct (ensure_ok _ _ H small u t ValidCall Call) as [Conv Reserve].
        specialize (Reserve m ro arrays obj). cbn zeta in Reserve. rewrite Arg in Reserve.
        destruct (Reserve base eq_refl Hist Roots Objects Member Found Life) as (Nonzero & New & Stable).
        eexists. split; [exact Conv|]. split; [exact New|]. split; [exact Stable|].
        split; [intro; now rewrite oid_eqb_refl|discriminate].
      - destruct (barrier_ok _ _ H u t ValidCall Call) as [Conv Preserve].
        destruct (Preserve small m ro arrays Hist Roots Objects) as [New Stable].
        exists arrays. split; [exact Conv|]. split; [exact New|]. split; [exact Stable|]. split; [discriminate|auto]. }
    destruct Effect as (arr & Conv & New & Stable & Result & Same).
    destruct (store_retained w md c l u t name small ro arrays arr rt (or_introl Kind) Ready H
      ltac:(destruct Kind as [->| ->]; exact ValidCall) Call Prefix Before Loan Storage New Stable) as [Ret Lock].
    destruct (Recover Conv) as (Back & After & Suspended & Active & Slots).
    apply (Done t small arr); try assumption. exact (eq_trans Lock Free).
Qed.

(** In a single file the processor follows the file schedule at each step. *)
Definition framed_call {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c ge hs :=
  @framed_call_by OutsideStep result rt os a c ge (FileRun a hs).
Definition store_call {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c ge hs :=
  @store_call_by OutsideStep result rt os a c ge (FileRun a hs).
