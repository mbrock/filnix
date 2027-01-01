(** A successful allocation adds one object to the IR memory. The
    collector may have discarded other objects during the call, so we
    add the new [[lower]] to the set that survived collection. *)

From Backend Require SelectPointerDemand.
From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64StaticUsesLines Amd64Checks Amd64NativeHeap
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectCopy SelectFile SelectStoreHelper SelectMap SelectMapKeep.
From Backend Require SelectPollFrame SelectLocalReserve SelectLocalSpace SelectAuxCut.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Grant.
Context (m : Memory.mem) (q : alloc_req) (base : Z) (K : SelectFootprint.tracked) (Safe : spares K m q base).
Context (w : world) (ro : oid -> bool) (t : machine).
Let more := grow K (new_id m base).
Let flags := fun x => if oid_eqb x (new_id m base) then false else ro x.
Let next := allocated m q base.

Lemma old_region b obj : object_region b (m_regions m) = Some obj -> K b \/ r_life obj = Freed ->
  object_region b (m_regions next) = Some obj /\ flags b = ro b.
Proof.
  intros Found Keep. destruct (spared_region _ _ _ _ _ _ Safe Found Keep) as [At Eq].
  split; [exact At|unfold flags; now rewrite Eq].
Qed.

Lemma old_home lw cap : home_lower w K m ro t lw cap -> home_lower w more next flags t lw cap.
Proof.
  intros [Data|[Function|[Opaque|(k & i & Cap & Eq & Held)]]]; [left|right; now left|right; right; now left|right; right; right; exists k,i; auto].
  destruct Data as [([|x obj Found] & Keep)|(x & obj & Found & Life & End & Cap & Ne & Name & Header)].
  - left. split; [constructor|now left].
  - assert (Kx : K x) by (destruct Keep as [Bad|(i & Eq & Kp)]; unfold object_cap in *; [destruct (ro x); discriminate|destruct (ro x),(ro i); congruence]).
    destruct (old_region _ _ Found (or_introl Kx)) as [At Flag]. left. split; [rewrite <- Flag; econstructor; exact At|right; exists x; rewrite Flag; split; [reflexivity|now left]].
  - destruct (old_region _ _ Found (or_intror Life)) as [At Flag]. right. exists x,obj. rewrite Flag. tauto.
Qed.

Lemma old_demands md fr bp skip : demands w md K m ro t fr bp skip -> demands w md more next flags t fr bp skip.
Proof. intros Old n p Member Need Skip Read d Slot. apply old_home. now apply (Old n p). Qed.

Lemma old_cache : cache_state w K m ro t -> cache_state w more next flags t.
Proof.
  intros Old n g flag Cache a b. destruct (Old _ _ _ Cache) as (A & B & Hit).
  split; [exact A|]. split; [exact B|]. intros X Y.
  destruct (Hit X Y) as (Addr & Lower & Keep & Flag & obj & Found & Kind & Life).
  destruct (old_region _ _ Found (or_introl Keep)) as [At Eq]. unfold b,more. rewrite Eq. split; [exact Addr|].
  split; [exact Lower|]. split; [now left|]. split; [exact Flag|]. exists obj. tauto.
Qed.
End Grant.

Definition allocator (aligned : bool) := if aligned then "filc_allocate_with_alignment" else "filc_allocate".

(** The allocator returns the header address. The compiler adds
    sixteen to reach the first payload byte. A new object starts
    writable and has no array of pointer bounds yet. *)
Theorem allocate_call_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c ge (mode : routing a) rep pc u
    w md K ro arrays s f st locals cs b ins j m fuel pl rc size al (aligned : bool) :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f st locals cs b ins j m fuel in let q := heap_req al size in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge (layout_of md) (cuts os md) rep c in
  validated md -> plain_module md -> no_dropped_reads md -> compiles_to_amd64 md (output_lines os) ->
  honest w rt -> SelectRuntime.ready w md c -> returns_outside a c /\ services mode w md c ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a c s l u -> backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> lock_state w (bytes u) (tls outer) = released -> tls u = tls s -> reg64_at u RSI = size ->
  (if aligned then reg64_at u RDX = al else al < 16) ->
  (max_allocation_size < size -> exists last, lreachable ge (layout_of md) l last /\ lfinal ge (layout_of md) last (Trap TooBig)) ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some (ins0 "call" [plt (allocator aligned)]) ->
  (forall t (K' : tracked) flags arr, let base := reg64_at t RAX + 16 in let mem' := allocated m q base in
    let next := at_inst f (after_poll st t) locals cs b ins j mem' fuel in
    valid_call w (allocator aligned) u -> call_helper rt (allocator aligned) u = Some t ->
    0 <= size <= max_allocation_size -> fresh m q base -> base + req_extent q <= 2^48 -> backed c t -> active_frame w md os a c s next t ->
    (forall d, K' d -> K d \/ d = new_id m base) ->
    (SelectLocalState.live w md c l u -> local_roots w md c l u K ro ->
      exists J, SelectLocalHomes.local_homes w md c l u J ro /\
        forall lw cap, home_lower w J m ro u lw cap -> home_lower w K' mem' flags u lw cap) ->
    (forall d, 8 <= d <= depth rc -> contents s t d = contents s u d) ->
    (stable w -> forall low n alt, fst (local_space w) <= low -> represents_memory w u alt ->
      SelectLocalSpace.room (low,snd (local_space w)) alt n ->
      SelectLocalSpace.room (low,snd (local_space w)) (allocated alt q base) n) ->
    retained_on w md c next t K' flags arr -> demands w md K' mem' flags t (lc_frame l) (get_reg S64 RBP t) [] ->
    suspended_demands w md c next t K' flags -> mapped_slots w outer K' mem' t -> lock_state w (bytes t) (tls outer) = released ->
    home_lower w K' mem' flags t base (Obj (new_id m base)) -> run (cuts os md (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros outer sy pm l q run Valid Plain Reads Built H Ready Out Fn Plan Ctx Check State Map Heap Live Wait Scanned Free TLS Arg Align Big Reach Line Done.
  refine (framed_call_by a c ge mode rep pc u w md K ro arrays s f st st locals cs b ins j m fuel pl rc (allocator aligned)
    Valid Plain Reads Built H Ready Out Fn Plan Ctx Check State Map Heap Live Wait Scanned TLS _ _ Reach Line _).
  - destruct aligned; unfold frame_helper,allocator; tauto.
  - intros why Stop. assert (Cases : why = Exhausted \/ (why = SizePanic /\ max_allocation_size < reg64_at u RSI) \/
        (why = AlignmentPanic /\ 262144 < reg64_at u RDX)).
    { destruct aligned; [exact Stop|]. destruct Stop; tauto. }
    destruct Cases as [->|[[-> Bad]|[-> Bad]]]; [now left| |now left].
    destruct (Big ltac:(lia)) as (last & Path & End). right. exists last,TooBig.
    split; [exact Path|]. split; [exact End|now left].
  - intros t small curr ValidCall Loan Call Storage Prefix At Subset Before Roots Now Trace Recover.
    assert (Effect : allocation_effect w small (represents_memory w) (loans w (allocator aligned) u) aligned u t).
    { destruct aligned; [exact (aligned_ok _ _ H small u t ValidCall Call)|exact (allocate_ok _ _ H small u t ValidCall Call)]. }
    destruct Effect as [Conv Reserve].
    specialize (Reserve m ro arrays (history_at _ _ _ _ _ _ _ _ Before) Roots (retained_heap _ _ _ _ _ _ _ _ Before)).
    assert (Request : heap_req (if aligned then reg64_at u RDX else 8) size = q).
    { destruct aligned; [now rewrite Align|]. unfold q,heap_req. rewrite (Z.max_r al 16) by lia. reflexivity. }
    cbn zeta in Reserve. rewrite Arg,Request in Reserve.
    destruct Reserve as (Size & Grant & End & Safe & Hist & _ & _ & _ & Rules & Protect & Space & Stable).
    destruct (Recover Conv) as (Back & After & Suspended & Active & Outer & Slots).
    destruct Before as [_ Lock Apart Private Data Meta Shadows Initial Held Hidden].
    destruct Storage as (_ & Stack & Locks & Same & Saved & _ & _ & Caches).
    destruct (Locks Lock Apart) as [Lock' Apart'].
    set (base := reg64_at t RAX + 16). set (more := grow small (new_id m base)).
    set (flags := fun x => if oid_eqb x (new_id m base) then false else ro x).
    assert (Nonneg : 0 <= size) by (rewrite <- Arg; apply get_reg_range).
    apply (Done t more flags (fun x => if oid_eqb x (new_id m base) then 0 else arrays x) ValidCall Call (conj Nonneg Size) Grant End Back).
    + destruct After. constructor; assumption.
    + intros d [Old|Eq]; auto.
    + intros Alive Local. exists small. split; [exact (proj2 (Trace Alive Local))|].
      intros lw cap. apply (old_home m q base small Safe).
    + destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
      destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
      pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
      destruct (here _ _ _ _ _ _ _ _ State) as (p & r & P0 & R0 & Body).
      change (Abi.lower_function sy f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
      change (allocated_context sy f pl = Some r) in R0. rewrite Ctx in R0. injection R0 as <-.
      intros d Range. apply read_at_agree. intros i I. cbn in I. pose proof (exit_apart _ _ _ Area).
      pose proof (exit_limit _ _ _ Area). pose proof (proj1 (proj2 (body_frame _ _ _ _ _ Body))). unfold at_slot in *.
      apply Stack; [apply lent_stack; unfold stack_slack; lia|lia|].
      destruct aligned; change (stack u + 0 <= stack s - 8 - d + i /\ True /\ True); intuition lia.
    + intros Local low n alt Start History Room.
      pose proof (SelectLocalReserve.allocator_avoids_locals w rt u t alt low _ n aligned H Local Start eq_refl Room
        History ValidCall Call) as Kept.
      cbn zeta in Kept. now rewrite Arg,Request in Kept.
    + constructor; try assumption.
      * exact (Stable c Loan Private).
      * apply (old_cache m q base small Safe). apply (cache_unchanged _ _ _ _ u t Data). destruct aligned; exact Caches.
      * exact (Protect c Loan Meta).
      * exact (Rules c Loan Shadows).
      * eapply keep_metadata; eassumption.
      * eapply held_helper with (name:=allocator aligned); [exact Ready|exact H|destruct aligned; exact ValidCall|exact Loan|exact Call|exact Prefix|eassumption|exact Held|apply (Space c Loan)| |].
        -- intros d D [Old|Eq]; [exact Old|]. subst d. destruct (Hidden _ D) as [e F]. now rewrite unused_id in F.
        -- intros lw cap Meta' Lower. apply (old_home m q base small Safe).
           eapply home_change; [exact Lower|reflexivity|auto|auto|auto|exact Meta'].
      * intros d D. destruct (Hidden _ D) as [e F]. exists e. change (object_region d (m_regions (allocated m q base)) = Some (mkRegion d e Memory.Stack Memory.Live)). rewrite (lookup_old m q base _ _ F).
        unfold retire,victim. destruct (req_kind q); reflexivity.
    + exact (old_demands m q base small Safe _ _ _ _ _ _ _ Active).
    + destruct Suspended as (ls & All & Links). exists ls. split; [|exact Links].
      destruct (suspended_at _ _ _ _ _ _ _ _ After) as (links & Chain & _).
      eapply SelectPointerDemand.waiting_move; [exact Chain| |apply (old_home m q base small Safe)| |exact All].
      * intros d n _ Found Own. split.
        -- change (object_region d (m_regions (allocated m q base)) = Some (mkRegion d (Values.addr d+n) Memory.Stack Memory.Live)). rewrite (lookup_old m q base _ _ Found). unfold retire,victim. destruct (req_kind q); reflexivity.
        -- intros i I. exact (SelectLocalFrame.old_byte _ _ _ _ _ _ Grant Found eq_refl eq_refl (Own i I)).
      * intros d e Found [Kept|Eq]; [exact Kept|]. subst d. now rewrite unused_id in Found.
    + eapply SelectAuxCut.grow; [exact (conj Outer Slots)| |intros; assumption].
      intros x obj Keep Found. split; [now left|]. exists obj. exact (proj1 (spared_region _ _ _ _ _ _ Safe Found (or_introl Keep))).
    + unfold outer. rewrite Same; [exact Free|destruct aligned; intros [Bad|[Bad|[Bad|[]]]]; discriminate].
    + left. left. fold base. replace (Obj (new_id m base)) with (object_cap (new_id m base) (flags (new_id m base))) by (unfold flags; now rewrite oid_eqb_refl).
      split; [|right; exists (new_id m base); split; [reflexivity|now right]].
      apply (RegionRoot _ _ (new_id m base) (mkRegion (new_id m base) (base + req_extent q) (req_kind q) Memory.Live)). cbn [allocated m_regions object_region r_id]. now rewrite oid_eqb_refl.
Qed.

(** In a single file the processor follows the file schedule at each step. *)
Definition allocate_call {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c ge hs :=
  @allocate_call_by OutsideStep result rt os a c ge (FileRun a hs).
