(** An ordinary caller must keep its stack links and live pointers
    intact while another file runs. We show that the frame it saves
    for an indirect call protects the same roots across files. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectRetained SelectLiveness SelectEntry SelectInv
  SelectLocal SelectFramed SelectProjection SelectContext SelectFramedSafety OpenIR OpenLocated OpenReplay
  SelectImport SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectStubLive SelectIndirectLink.
From Backend Require SelectSuspended SelectCrossCaller SelectCrossMap SelectMapOrigin SelectRelease SelectHomes.
From Backend Require HitPush SelectIndirectFrame SelectMixed.
Import ListNotations.
Local Open Scope Z_scope.

(** Registration depends on where the arguments live, so it works
    for any converted values that occupy those same locations. *)
Theorem protect w md os {rt} (a : addresses rt (output_lines os)) ge c l site b pl rc s u ls K ro arrays v k e xs zs :
  let symbol := symbol_name b in
  let base := call_machine c in let f := lf_fn (lc_frame l) in let m := lc_mem l in
  let entry := push_address v k in let inner := mkFunctionCall symbol (callee b) [] m entry in
  let cs := waiting_calls l site in let nodes := frame_link rc s :: ls in
  let F := import_context md c l site b k entry nodes K ro arrays in
  let pop := SelectRelease.packet_bytes inner in
  let loan := lent inner in
  let D := snapshot md cs nodes c inner (registered_frame w) loan K in
  program_ok md ge -> ready w md c -> honest w rt -> open_reached LinkedIR.E_boundary md ge c l ->
  open_replay LinkedIR.E_boundary md ge c l -> invocation_at l site -> active_frame w md os a c s l u ->
  SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> In (IFunc f) md ->
  SelectSuspended.call_suffix (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 -> chain md base (lc_callers l) s u ls ->
  Forall2 (SelectSuspended.caller md rt u) (lc_callers l) ls -> retained_on w md c l u K ro arrays ->
  active_demands w md c l u K ro -> caller_demands w md c l u K ro -> backed c u ->
  SelectMap.mapped_slots w base K m u -> lock_state w (bytes u) (tls base) = released ->
  0 <= pop <= stack_slack - 16 -> pop mod 16 = 0 ->
  mapped v = mapped u -> stack v + pop = stack u -> tls v = tls s ->
  (forall x, x < stack v \/ stack u <= x -> bytes v x = bytes u x) -> get_reg S64 RBP v = get_reg S64 RBP u ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  SelectMixed.mixed rc s u e (fun lw cap => forall A B, active_demands w md c l u A B -> home_lower w A m B u lw cap) (site_args site) xs zs ->
  HitPush.protected w F m entry /\ surviving base entry /\ SelectCrossMap.rows w md base entry (top entry) /\
  SelectMap.outer_mapped base entry /\ SelectMixed.mixed rc s u e (HitPush.roots_at w F entry m) (site_args site) xs zs /\
  stack entry + 8 + pop <= stack base /\
  exists thread, forall ys, let child := SelectImport.invoke b ys m v k in valid_context w F child /\ registered_at w thread child F D.
Proof.
  intros symbol base f m entry inner cs nodes F pop loan D Program Ready Honest Reach Replay Site State Locals Homes Member Suffix Plan Ctx Framed Depth Chain Count Heap Active Older Back Slots Free Room Even Map SP Thread Bytes BP Regs Given.
  destruct (SelectIndirectFrame.protect w md os a ge c l site b pl rc s u ls K ro arrays v k symbol [] true Program Ready Honest Reach Site State Locals Homes Member Suffix Plan Ctx Framed Depth Chain Count Heap Active Older Back Slots Free Room Even Map SP Thread Bytes BP Regs)
    as (Saved & Child & Pos & Align & Low & Back' & Prior & Lock & Context & [thread Reg] & Typed & Apart & Meta & _ & Strict & Past & Rows & Pages & _ & _ & Live).
  fold entry in Child,Align,Low,Back',Prior,Lock,Context,Reg,Typed,Apart,Meta,Strict,Past,Rows,Pages,Live.
  destruct (chain_bounds _ _ _ _ _ _ Child) as (_ & Limit & TLS).
  pose proof (chain_links _ _ _ _ _ _ Child) as Prefix.
  replace (top_link entry entry) with (top_link base entry) in Prefix by (unfold top_link;now rewrite TLS).
  split.
  - rewrite <- Limit in Low. rewrite <- TLS in Lock.
    split;[exact Low|]. split;[exact Align|]. split;[exact Back'|]. split;[exact Limit|]. split;[exact TLS|].
    split;[exact Strict|]. split;[exact (project_heap _ _ _ _ _ _ _ _ Prior)|]. split;[exact Lock|]. split;[exact Prefix|].
    split;[exact Typed|]. split;[exact Apart|]. split;[exact (open_bytes _ _ _ _ _ Program Ready Reach)|].
    exact (conj (proj1 Replay) (proj1 (proj2 Replay))).
  - split;[exact Past|]. split;[exact Rows|]. split;[exact Pages|]. split.
    + clear -Given Live Meta. induction Given;[constructor|now apply SelectMixed.scalar|].
      apply SelectMixed.pointer;auto. eapply home_change;[exact (H2 _ _ Live)|reflexivity|auto|auto|auto|exact Meta].
    + split; [|exists thread; intros ys; exact (conj Context Reg)].
      pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High.
      destruct (here _ _ _ _ _ _ _ _ State) as (p & z & P0 & A0 & Body).
      change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
      change (allocated_context (Abi.module_symbols md) f pl = Some z) in A0. rewrite Ctx in A0. injection A0 as <-.
      pose proof (proj1 (call_space _ _ _ _ _ _ _ _ Ready Back Chain (body_frame _ _ _ _ _ Body)
        (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Framed (entry_aligned _ _ _ _ _ _ _ _ State) Depth)) as Range.
      change (stack entry + 8 + pop = stack u) in Pos. rewrite Pos. exact (Z.le_trans _ _ _ (proj2 Range) High).
Qed.
