(** The indirect call enters another file without a thunk. The fast
    entry uses registers and the generic entry uses the thread buffer.
    Neither may borrow any of the caller's stack slots. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectRetained SelectLiveness SelectEntry SelectInv
  SelectLocal SelectFramed SelectProjection SelectContext SelectFramedSafety OpenIR OpenLocated OpenReplay
  SelectImport SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectStubLive SelectIndirectLink.
From Backend Require SelectSuspended SelectCrossCaller SelectCrossMap SelectMapOrigin.
Import ListNotations.
Local Open Scope Z_scope.

Theorem protect w md os {rt} (a : addresses rt (output_lines os)) ge c l site b pl rc s u ls K ro arrays v k symbol xs :
  let base := call_machine c in let f := lf_fn (lc_frame l) in let m := lc_mem l in
  let entry := push_address v k in let inner := mkFunctionCall symbol (callee b) xs m entry in
  let cs := waiting_calls l site in let nodes := frame_link rc s :: ls in
  let F := import_context md c l site b k entry nodes K ro arrays in
  let D := snapshot md cs nodes c inner (registered_frame w) (reserved entry) K in
  program_ok md ge -> ready w md c -> honest w rt -> open_reached LinkedIR.E_boundary md ge c l ->
  invocation_at l site -> active_frame w md os a c s l u -> In (IFunc f) md ->
  SelectSuspended.call_suffix (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 -> chain md base (lc_callers l) s u ls ->
  Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls -> retained_on w md c l u K ro arrays ->
  active_demands w md c l u K ro -> caller_demands w md c l u K ro -> backed c u ->
  SelectMap.mapped_slots w base K m u -> lock_state w (bytes u) (tls base) = released ->
  mapped v = mapped u -> stack v = stack u -> tls v = tls s ->
  (forall x, ~ cc s x -> bytes v x = bytes u x) -> get_reg S64 RBP v = get_reg S64 RBP u ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  suspended md base (lc_callers l) s u ls rc entry entry /\ chain md base cs entry entry nodes /\
  stack entry + 8 = stack u /\ stack entry mod 16 = 8 /\ limit base - stack_slack + 8 <= stack entry /\
  backed c entry /\ retained_on w md c l entry K ro arrays /\ lock_state w (bytes entry) (tls base) = released /\
  valid_context w F inner /\ (exists thread, registered_generic w thread inner F D) /\
  typed (saved F) w K m ro entry /\ separated (saved F) K m arrays /\
  metadata_kept w u entry /\ (forall x, stack entry+8 <= x < stack base+8 -> ~ reserved entry x) /\
  stack entry < stack base /\ surviving base entry /\ SelectCrossMap.rows w md base entry (top entry) /\
  SelectMap.outer_mapped base entry /\ Forall2 (waiting w md K m ro entry) cs nodes /\
  active_demands w md c l u (SelectCrossMap.live w K entry m) ro.
Proof.
  intros base f m entry inner cs nodes F D Program Ready Honest Reach Site State Member Suffix Plan Ctx Framed Depth
    Chain Count Heap Active Older Back Slots Free Map SP Thread Bytes BP Regs.
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (here _ _ _ _ _ _ _ _ State) as (p & z & P0 & A & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some z) in A. rewrite Ctx in A. injection A as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area. pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (call_space _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed (entry_aligned _ _ _ _ _ _ _ _ State) Depth)
    as (Range & Floor & Align & _ & Apart & NZ & Sep & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS). fold base in Apart.
  pose proof (initial_cc _ _ _ Ready) as Space.
  assert (Pos : stack entry = stack u-8) by (unfold entry; rewrite pushed_stack; lia).
  assert (Low : limit base - stack_slack + 8 <= stack entry) by (unfold stack_slack; lia).
  assert (Safe : forall x, stack u <= x < stack base+8 -> ~ cc base x).
  { intros x X Hit. apply (proj2 (proj2 Space x Hit)). fold base. lia. }
  assert (Kept : forall x, stack u <= x < stack base+8 \/ tls s <= x < tls s+24 -> bytes v x = bytes u x).
  { intros x [X|X]; apply Bytes; [unfold cc; rewrite TLS; now apply Safe|unfold cc,cc_at; lia]. }
  pose proof (private_bounds md f pl rc s u Valid Member Plan Ctx Framed Area) as Bounds.
  destruct (push_packet_frame md base (lc_callers l) s u ls (resume_frame_at site (lc_frame l) (lf_store (lc_frame l)))
    (mkPending (site_result site) None) pl rc v k Chain Plan Ctx Body ltac:(lia) ltac:(lia) Thread (fun p _ => Kept p)
    BP Regs ltac:(lia) (SelectInv.current_limit _ _ _ _ _ _ _ _ State) ltac:(rewrite (proj1 (proj2 Frame)); exact Bounds)
    ltac:(auto)) as [Saved Child]. rewrite Framed in Child. fold entry cs nodes in Child. fold entry in Saved.
  assert (Same : forall x, x < stack entry \/ stack u <= x -> ~ cc base x -> bytes entry x = bytes u x).
  { intros x Out Away. unfold entry,push_address. cbn [bytes set_reg set_bytes].
    rewrite wrap_small by (pose proof (get_reg_range S64 RSP v); fold (stack v) in *; lia).
    unfold write_at. rewrite write_bytes_outside by (cbn; lia). apply Bytes. unfold cc. now rewrite TLS. }
  destruct (stub_live LinkedIR.E_boundary w md os a ge c l site pl rc s u ls entry K ro arrays Program Ready Honest Reach Site State Member
    Suffix Plan Ctx Framed Chain Count Saved Map Same ltac:(fold base; lia) Heap Active Older Back Slots Free)
    as (Scan & New & Lock & Parents & Linked & All).
  assert (Back' : backed c entry) by (intros x X; change (mapped v x = mapped base x); rewrite Map; now apply Back).
  assert (Eq : tls entry = tls base) by (unfold entry; now rewrite pushed_tls,Thread).
  destruct (thunk_roots w md rt c l entry entry cs nodes K ro arrays Valid Plain Reads Ready Honest Child Parents Linked
    Back' New Scan Lock All ltac:(fold base; lia) Eq eq_refl ltac:(auto)) as (_ & Top & _ & _ & _ & _ & _ & Trace & Shape).
  assert (Away : forall x, stack entry+8 <= x < stack base+8 -> ~ reserved entry x).
  { intros x X [Loan|[Loan|Loan]]; [lia|rewrite Eq in Loan; lia|]. apply (Safe x ltac:(lia)). unfold cc in *. now rewrite <- Eq. }
  destruct (register_call w md c inner l cs entry (frame_link rc s) ls K ro arrays (reserved entry) Ready New Child Top All
    Trace ltac:(change (limit base - stack_slack <= stack entry <= stack entry); lia) Eq
    ltac:(intros x [Loan|Loan]; [left; lia|right; right; unfold cc in Loan; now rewrite Eq in Loan]) Away)
    as ([thread Confined] & Number & Caches).
  assert (Current : typed (saved F) w K m ro entry)
    by (intros x cap Slot; exact (proj2 (projected_words _ _ _ _ _ _ _ _ _ _ Child All x cap Slot))).
  assert (Separate : separated (saved F) K m arrays).
  { intros x X p obj Live Found. change (stack entry+8 <= x < stack base+8) in X.
    assert (Span : reserved base x) by (left; lia).
    destruct (protected_at _ _ _ _ _ _ _ _ New x (protect_reserved _ _ _ _ _ _ _ Span) p obj Live Found) as [H Aux].
    split; [lia|exact Aux]. }
  split; [exact Saved|]. split; [exact Child|]. split; [lia|]. split; [now rewrite Pos,Zminus_mod,Align|].
  split; [exact Low|]. split; [exact Back'|]. split; [exact New|]. split; [exact Lock|].
  split; [exact (conj Linked (conj Trace (conj (fun _ H => H) Shape)))|]. split.
  2: { split; [exact Current|]. split; [exact Separate|]. split.
       { apply (private_metadata _ _ _ _ _ Ready). intros x X. fold base in X.
         split; [apply Same; [lia|tauto]|change (mapped v x = mapped u x); now rewrite Map]. }
       pose proof (linked_origins _ _ Honest) as Origins. pose proof (metadata_at _ _ _ _ _ _ _ _ New) as Images.
       split; [exact Away|]. split; [lia|]. split; [exact (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ New))|].
       split; [exact (SelectCrossMap.suspended_rows _ _ _ _ _ _ _ _ Ready Origins Images Child Parents ltac:(lia))|].
       split; [exact (proj1 Scan)|]. split; [exact All|]. destruct Site as [i [At _]]. unfold active_demands in *. rewrite At in Active |- *.
       destruct Saved as (_ & Keep & _ & _ & _ & Parent & Head & _).
       assert (First : top entry = frame_link rc s).
       { change (top_link entry entry = frame_link rc s). unfold top_link at 1. rewrite Parent.
         fold (top_link s entry). now rewrite Head,(frame_top _ _ _ Frame),Framed. }
       assert (Nonzero : top entry <> 0) by congruence.
       inversion Parents as [|? ? ? ? Caller _]. destruct Caller as (_ & _ & _ & which & Kind & Symbol).
       eapply SelectCrossCaller.live_demands with (s:=s) (pl:=pl) (rc:=rc) (K:=K);
         [exact Valid|exact Member|exact Plan|exact Ctx|exact First|exact Nonzero| | |exact Frame|exact Keep|exact Active].
       - unfold saved_origin. rewrite (proj2 (Z.eqb_neq _ _) Nonzero),First.
         exact (SelectMapOrigin.loaded_origin _ _ _ _ _ _ _ _ _ Ready Origins Images Member Plan Kind Symbol).
       - unfold saved_origin. rewrite (proj2 (Z.eqb_neq _ _) Nonzero),Eq.
         change (top_link base entry = top entry) in Top. rewrite <- Top. exact (proj1 Shape). }
  exists thread. split; [|split; [intros; reflexivity|split; intros; reflexivity]].
  split; [exact Confined|]. split; [exact Number|]. split; [exact Caches|].
  destruct (outside_at _ _ _ _ _ _ _ _ New) as [_ Prior Old _]. split.
  - intros x cap [A|A]; [exact (Prior x cap A)|exact (Current x cap A)].
  - intros x [A|[A _]]; [exact (Old x A)|exact (Separate x A)].
Qed.
