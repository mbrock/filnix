(** A [[getter]] can run the collector before it returns a pointer.
    The caller supplies its own stack map because the getter does
    not add a link to the chain of frames. *)

From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs EmitData Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64GetterLayout Amd64GetterCache Amd64GetterCold
  Amd64Checks Amd64NativeHeap Amd64File Amd64AuditDecode Amd64LoopGuard Amd64AuditTransfer
  Amd64AuditRegisters Amd64Labels Amd64AuditCompiler Amd64Compiled Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectFile SelectFragment SelectReturn SelectCall
  SelectDriver SelectStack SelectGetter SelectHelper SelectCold SelectGetterCall SelectGetterFrame
  SelectInv SelectCopy SelectRuntimePoll SelectCollect SelectPoll SelectFunctionGet SelectGetterForm SelectMap SelectMapHelper SelectMoves.
From Backend Require SelectTrace SelectPollFrame SelectSuspended SelectAuxGetter SelectAuxKeep SelectAuxOrigin SelectMapActive SelectMapOrigin SelectMapStack.
From Backend Require Import SelectRouting.
From Backend Require SelectAtomicFrame SelectAlias SelectWeak SelectImportSegment SelectRun OpenLocated.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** A call that leaves the file must return the same pointer and
    preserve the same roots as a call handled by the file machine. *)
Definition getter_return w md ge c n u l K ro t :=
  exists b cap K' ro' arr, lookup n (ge_globals ge) = Some (mkPtr b cap) /\
    intact w c u t /\ (word_at t (top u+8) = word_at u (top u+8) \/ word_at t (top u+8) = passed u) /\
    lock_state w (bytes t) (tls (call_machine c)) = released /\ reg64_at t RAX = b /\ reg64_at t RDX = b /\
    growth (lc_mem l) K K' ro ro' /\ retained_on w md c l t K' ro' arr /\
    home_lower w K' (lc_mem l) ro' t b cap.

Definition crossing policy code w md ge c n := forall pc u l K ro arrays,
  let s := call_machine c in let line := ins0 "call" [plt (getter_symbol (name_text n))] in
  nth_error code pc = Some line -> (S pc < List.length code)%nat -> SelectRun.leaves policy line u = true ->
  32 <= stack u <= stack s -> stack u mod 16 = 0 -> limit u = limit s -> limit s <= stack u ->
  (stack s+8 <= tls s \/ tls s+24 <= stack u-32) ->
  (forall off, In off [8;16;24;32] -> accessible S64 (stack u-off) u = true) ->
  retained_on w md c l u K ro arrays -> SelectCold.entry_roots w c l K u ->
  (forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall x, ~ (limit s - stack_slack <= x < stack u) -> bytes t x = bytes u x) -> intact w c u t) ->
  exists accept, SelectRun.request policy c pc line u accept /\ forall t, accept t ->
    getter_return w md ge c n u l K ro t.

Theorem getter_roots_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c ge (mode : routing a) rep pc u
    w md K ro arrays n (remote : bool) (Route : stays mode (ins0 "call" [get_operand remote n]) u \/
      (remote = true /\ label_pc (output_lines os) (getter_symbol (name_text n)) = None /\
       crossing (policy_of mode) (output_lines os) w md ge c n)) s f st locals cs b ins j m fuel pl rc :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge (layout_of md) (cuts os md) rep c in
  validated md -> plain_module md -> no_dropped_reads md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> environment_of md rt ge -> honest w rt -> SelectRuntime.ready w md c ->
  returns_outside a c /\ services mode w md c ->
  ((remote = true /\ (value_only_import md n \/ outside_name md n) /\
      (forall x, function_lower w n = Some x -> lookup n (ge_globals ge) = Some (mkPtr x (Fn n))) /\
      label_pc (output_lines os) (getter_symbol (name_text n)) = None) \/
    SelectWeak.object_value w md ge n \/ exists target dst,
      label_pc (output_lines os) (getter_symbol (name_text n)) = Some dst /\
      SelectImportSegment.straight md os dst (SelectWeak.alias_body md target) /\
      lookup n (ge_globals ge) = lookup target (ge_globals ge) /\ SelectWeak.object_value w md ge target /\
      forall t, stays mode (ins0 "call" [get_operand (negb (alias_target_local (Abi.module_symbols md) target)) target]) t) ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> SelectPollFrame.check pm rc = true ->
  active_frame w md os a c s l u -> backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> lock_state w (bytes u) (tls outer) = released -> tls u = tls s ->
  symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (reg64_at u RSI) ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some (ins0 "call" [get_operand remote n]) ->
  (S pc < List.length (output_lines os))%nat ->
  (forall t x cap K' ro' arr, let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
    lookup n (ge_globals ge) = Some (mkPtr x cap) ->
    get_reg S64 RAX t = x -> get_reg S64 RDX t = x -> backed c t -> active_frame w md os a c s next t ->
    retained_on w md c l t K' ro' arr -> demands w md K' m ro' t (lc_frame l) (get_reg S64 RBP t) [] ->
    suspended_demands w md c l t K' ro' -> mapped_slots w outer K' m t -> lock_state w (bytes t) (tls outer) = released ->
    home_lower w K' m ro' t x cap ->
    (forall h obj, K' h -> object_region h (m_regions m) = Some obj -> r_kind obj = Stack -> K h) ->
    (SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> SelectLocalHomes.local_homes w md c l u K' ro') ->
    (forall d, slot_ok rc s u d -> contents s t d = contents s u d) ->
    run (cuts os md (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros outer sy pm l run Valid Plain Reads Built Unique Env H Ready Out Test Fn Plan Ctx Check State Map Heap Live Wait Scanned Free TLS Symbol Reach Line Size Done.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  pose proof (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents Wait) as All.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  change (Abi.lower_function sy f = Some pl') in P. change (allocated_context sy f pl' = Some rc') in C.
  rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (SelectPollFrame.slow_frame w md c pm rc s st u Ready Check Area Body High Limit Thread
    (entry_aligned _ _ _ _ _ _ _ _ State) TLS) as (Range & Align & Protect & NZ & _ & _ & End & _).
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Check; rewrite !andb_true_iff in Check; tauto).
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (Low : stack u <= top u).
  { rewrite (proj1 (previous _ _ _ Frame Framed TLS)), (proj1 (proj2 Frame)).
    pose proof (proj1 (exit_link _ _ _ Area Framed)). unfold frame_link,at_slot. lia. }
  assert (Passed : passed u = reg64_at u RSI).
  { destruct (linked_origin w md c rt f "c" Ready H Fn ltac:(now left)) as (o & info & Listed & Addr & _).
    rewrite Symbol in Addr. injection Addr as <-. unfold passed.
    pose proof (proj1 (proj1 (proj2 (initial_origins _ _ _ Ready)) _ _ Listed)) as Nonzero.
    apply Z.eqb_neq in Nonzero. now rewrite Nonzero. }
  rewrite <- Passed in Symbol.
  destruct (collect_frame w md rt c l s u ls (passed u) "c" pl rc K ro arrays st Valid Plain Reads Ready H Map Chain Parents
    ltac:(lia) TLS NZ Fn Plan Ctx Framed Body ltac:(right; now left) Symbol Heap Live (proj2 (proj2 Scanned)) All) as (Kept & Roots & Now & Older).
  assert (Entry : entry_roots w c l (plain (fun x => K x /\ traced w K u (passed u) m x)) u).
  { split; [exact (eq_trans TLS Thread)|]. split; [exact Free|]. split; [exact Low|]. split.
    - unfold reg64_at. rewrite (proj1 Frame). split; [lia|].
      rewrite Z.sub_add. exact High.
    - split; [eapply bounds; [exact (links _ _ _ _ _ _ _ _ State)|exact High|exact Frame|exact Framed|exact TLS|exact Low|lia]|].
      split; [eapply active_prefix; [exact Chain|exact Frame|exact Framed|exact (eq_trans TLS Thread)| |exact NZ|]; lia|].
      split; [|exact Roots].
      pose proof (linked_origins _ _ H) as Origins.
      pose proof (metadata_at _ _ _ _ _ _ _ _ Heap) as Meta.
      pose proof (proj1 (SelectMapActive.active_shape w md os rt a c s l u K ro arrays Valid Ready Origins Map Fn State Heap (proj1 Scanned))) as Shape.
      destruct (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed) as (old & Which & Addr).
      rewrite <- (proj1 (previous _ _ _ Frame Framed TLS)) in Addr.
      pose proof (SelectMapOrigin.loaded_origin _ _ _ _ _ _ _ _ _ Ready Origins Meta Fn Plan Which Addr) as Old.
      pose proof (SelectMapOrigin.loaded_origin _ _ _ _ _ _ _ "c"%string _ Ready Origins Meta Fn Plan (or_intror (or_introl eq_refl)) Symbol) as New.
      split; [exact (SelectAuxGetter.agree_loaded _ _ _ _ _ New Old)|].
      assert (Head : top_link outer u = top u) by (unfold outer,top_link; rewrite <- Thread,<- TLS; reflexivity).
      destruct Scanned as (_ & Words & Arrays). fold outer in Shape. rewrite Head in Shape,Words,Arrays.
      pose proof (proj1 (SelectAuxOrigin.switch_aux _ _ _ _ _ _ _ _ _ Old New Arrays)) as Rows.
      pose proof (proj2 (proj1 (SelectMapOrigin.switch_origin _ _ _ _ _ _ _ _ _ _ Old New (conj Shape Words)))) as Seen.
      intros p o Path. split.
      + apply SelectMapStack.split_chain in Path; [|exact NZ]. destruct Path as [[-> _]|Prior]; [lia|].
        unfold SelectMapStack.prior_origin in Prior. rewrite (proj2 (previous _ _ _ Frame Framed TLS)) in Prior.
        pose proof (proj1 (links _ _ _ _ _ _ _ _ State _ _ Prior)). lia.
      + destruct (Seen _ _ Path) as (_ & _ & _ & _ & _ & _ & Listed & _).
        split; [exact Listed|]. intros i I. destruct (proj2 (Rows _ _ Path) i I) as (Good & Apart & _).
        split; [exact Listed|]. split; [exact I|]. split; [eapply SelectAuxKeep.lower_floor; [|exact Good]; unfold outer; lia|exact Apart]. }
  assert (Space : 32 <= stack u <= stack (call_machine c)).
  { destruct (initial_call _ _ _ Ready) as [[_ (spec & env & _ & _ & _ & Init & (_ & _ & _ & Floor & _) & _)] _].
    rewrite <- Init in Floor. unfold stack_slack in Floor. lia. }
  assert (Sep : stack (call_machine c)+8 <= tls (call_machine c) \/ tls (call_machine c)+24 <= stack u-32).
  { destruct (initial_call _ _ _ Ready) as [[_ (spec & env & _ & _ & _ & Init & (_ & _ & _ & _ & [Apart _]) & _)] _].
    change (tls (Amd64AuditWorld.initial env)+24 <= limit (Amd64AuditWorld.initial env)-stack_slack \/
      stack (Amd64AuditWorld.initial env)+8 <= tls (Amd64AuditWorld.initial env)) in Apart.
    rewrite <- Init in Apart. unfold stack_slack in Apart. lia. }
  assert (LimitNow : limit u = limit (call_machine c)).
  { unfold limit at 1. rewrite TLS. exact (eq_trans (current_limit _ _ _ _ _ _ _ _ State) Limit). }
  enough (Continue : forall t x cap K' ro' arr, lookup n (ge_globals ge) = Some (mkPtr x cap) ->
    intact w c u t -> (word_at t (top u+8) = word_at u (top u+8) \/ word_at t (top u+8) = passed u) ->
    lock_state w (bytes t) (tls outer) = released -> reg64_at t RAX = x -> reg64_at t RDX = x ->
    growth m (plain (fun i => K i /\ traced w K u (passed u) m i)) K' ro ro' -> retained_on w md c l t K' ro' arr ->
    home_lower w K' m ro' t x cap -> run (cuts os md (S pc)) l (S pc) t).
  { assert (ProtectPair : forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
      (forall x, ~ (limit outer - stack_slack <= x < stack u) -> bytes t x = bytes u x) -> intact w c u t).
    { intros t Saved Mapped Bytes. refine (SelectAtomicFrame.atomic_intact w md c s u t rc Ready
        (links _ _ _ _ _ _ _ _ State) Frame Framed TLS Thread (proj1 Range) Low _ High Saved Mapped (fun x Away _ => Bytes x Away)).
      rewrite (proj1 (previous _ _ _ Frame Framed TLS)); pose proof (proj1 (exit_link _ _ _ Area Framed));
        unfold frame_link,at_slot in *; lia. }
    assert (Access : forall off, In off [8;16;24;32] -> accessible S64 (stack u-off) u = true).
    { intros off I. assert (8 <= off <= 32) by (destruct I as [<-|[<-|[<-|[<-|[]]]]]; lia).
      apply (SelectTrace.stack_word w md c); auto; unfold stack_slack; lia. }
    destruct (SelectRun.leaves (policy_of mode) (ins0 "call" [get_operand remote n]) u) eqn:Away.
    { destruct Route as [Here|[-> [Label Cross]]]; [unfold stays in Here; congruence|].
      destruct (Cross pc u l _ ro arrays Line Size Away Space Align LimitNow (proj1 Range) Sep Access Kept Entry ProtectPair)
          as (accept & Request & Resume).
        apply as_tree. eapply SelectRun.transfer; [exact Line| |exact Away|exact Request|].
        + exists (Basic (Invoke (getter_symbol (name_text n)))). split.
          * unfold file_decode. change (local_call _ _) with (label_pc (output_lines os) (getter_symbol (name_text n))). now rewrite Label.
          * intros p len need Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
            left. left. fold (stack u). rewrite wrap_small; [unfold stack_slack; lia|]. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia.
        + intros t Accepted _. destruct (Resume t Accepted) as (x & cap & K' & ro' & arr & Lookup & Keep & Word & Lock & AX & DX & Grow & After & Root).
          exists l. split; [apply OpenLocated.lift_run,rt_refl|]. apply as_tree. exact (Continue t x cap K' ro' arr Lookup Keep Word Lock AX DX Grow After Root).
    }
    clear Route. assert (Route : stays mode (ins0 "call" [get_operand remote n]) u) by exact Away.
    destruct Test as [External|[Local|(target & dst & Label & Body' & Same & Obj & Inner)]].
    3: { refine (SelectAlias.alias_run_by a c ge _ mode rep l pc u w md _ ro arrays n remote target dst Built Unique Env H Ready Out
           Label Body' Same Obj Route Inner Kept Entry Reach Line Size Space (proj1 Range) Align Sep _ _ _ _ LimitNow Continue);
           apply (SelectTrace.stack_word w md c); auto; unfold stack_slack; lia. }
    all: refine (getter_call_run_by a c ge _ mode rep l pc u w md _ ro arrays n remote Route Built Unique Env H Ready Out _ Kept Entry Reach Line Size
      ltac:(lia) ltac:(lia) Align ltac:(lia) _ _ LimitNow _ Continue).
    1: left; exact (conj (proj1 External) (conj (proj1 Range) (proj2 External))).
    4: now right.
    all: try (apply (SelectTrace.stack_word w md c); auto; unfold stack_slack; lia).
    all: intros _; exact ProtectPair. }
  intros t x cap K' ro' arr Lookup Keep Origin Lock Addr Lower Grow New Root.
  assert (Meta : metadata_kept w u t).
  { intros y Y. destruct (metadata_at _ _ _ _ _ _ _ _ Heap y Y) as [A B].
    rewrite A,B. exact (metadata_at _ _ _ _ _ _ _ _ New y Y). }
  pose proof (linked_origins _ _ H) as Origins.
  pose proof (collect_map w md os rt a c s l u u K ro arrays pl rc "c" (passed u) Valid Ready Origins Map Fn Plan Ctx Framed State Heap Scanned
    ltac:(unfold top_link; rewrite <- Thread,<- TLS; reflexivity) eq_refl eq_refl ltac:(right; now left) Symbol) as [Small Trace].
  destruct (returned w md os rt a c s f st locals cs b ins j m fuel u t pl rc ls _ ro K' ro' st arrays Valid Ready Origins Fn Kept Small State Map Chain Parents
    Plan Ctx Framed Body Protect NZ Low ltac:(lia) (proj1 Range) ltac:(unfold outer; lia) Keep
    ltac:(destruct Origin as [Same|Changed]; [now left|right; now rewrite Changed]) Meta Grow Now Older)
    as (Back & After & Suspended & Active & Slots).
  apply (Done t x cap K' ro' arr); try assumption.
  - intros h obj NewRoot Found Kind. exact (proj1 (proj2 (proj2 Grow) h obj NewRoot Found Kind)).
  - intros Alive Local p r P C F y k d o e Y E T X i I.
    pose proof (proj2 (Trace ltac:(discriminate) Alive Local) p r P C F y k d o e Y E T X i I) as Old.
    eapply home_change; [exact Old|reflexivity|exact (proj1 Grow)|exact (proj1 (proj2 Grow))|intros; now split].
  - intros d Good.
    pose proof (convention_after w c s u t Keep (eq_trans TLS Thread) (proj1 Frame) (proj1 Range) High ltac:(unfold outer; lia)) as Conv.
    refine (proj1 (stack_kept _ _ _ _ (proj1 Conv) (at_slot s d) _)).
    unfold stack_word. rewrite (proj1 (previous _ _ _ Frame Framed TLS)).
    change (reg64_at u RSP) with (stack u). change (reg64_at u RBP) with (get_reg S64 RBP u).
    rewrite (proj1 Frame),(proj1 (proj2 Frame)). pose proof (slot_origin _ _ _ _ Good Framed).
    pose proof (slot_range _ _ _ _ Good). unfold at_slot in *. lia.
Qed.

(** In a single file the processor follows the file schedule at each step. *)
Definition getter_roots {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c ge hs rep pc u w md K ro arrays n remote :=
  @getter_roots_by OutsideStep result rt os a c ge (FileRun a hs) rep pc u w md K ro arrays n remote (or_introl eq_refl).
