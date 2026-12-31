(** A call to free returns no value. We restore the caller's live
    pointers from the stack and test the exception bit. The [[region]]
    that changed keeps its identity even though its bounds are empty. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Runtime Identity Single ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64Procedure Amd64File
  Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation LocatedLive Gimso SelectRep SelectFile SelectFragment
  SelectStack SelectFlight SelectCall SelectDriver SelectInv SelectResult SelectRetained SelectProjection SelectLiveness
  OpenIR OpenLocated OpenReplay SelectImportRoots SelectImportResult SelectImportResume SelectImportExit
  SelectFreeStep SelectFreeHeap.
From Backend Require SelectRuntime SelectMap RootSaved RootRecovery RootMoves PacketRoot ProviderRoot ColdOrigin History.
Import ListNotations.
Local Open Scope Z_scope.

Theorem resume_free {result : FileCall.exit_contract} w md os {rt} (a : addresses rt (output_lines os)) ge c root l site src p m t entry parent pl rc ls K ro arrays pc :
  let base := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let st := refresh (lf_store lf) t in let next := resume_at l site m st in let links := frame_link rc parent :: ls in
  program_ok md ge -> RootSaved.setup w md c root -> reached md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  frame_ready l -> local_objects f = [] -> call_at l site -> site_result site = CVoid -> invocation md ge l site src p ->
  free_res (WPtr p) (lc_mem l) = Some (ok,m) -> objects_fit (m_regions m) -> freed_empty (m_regions m) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> active_frame w md os a root parent (mkLConfig (with_store lf st) (lc_callers l) (lc_mem l) (lc_fuel l)) t ->
  PacketRoot.backed c t -> chain md (call_machine root) (lc_callers l) parent t ls -> waiting_all w md K m ro t (lc_callers l) ls ->
  SelectRuntime.typed (projection md (waiting_calls l site) links base entry) w K m ro t ->
  retained_on w md c next t K ro arrays -> SelectMap.mapped_slots w base K m t -> SelectRuntime.lock_state w (bytes t) (tls base) = SelectRuntime.released ->
  Z.land (get_reg S8 RAX t) 1 = 0 ->
  lstep ge (layout_of md) l next /\ History.paid w (lc_mem l) m /\
  (balance w true c lf (lc_callers l) (lc_mem l) -> balance w true c lf (lc_callers l) m) /\
  reached md ge c next /\ open_replay LinkedIR.E_boundary md ge c next /\ frame_ready next /\
  fragment result a root ge (layout_of md) (RootMoves.resumed w md os a c root t parent next)
    (rfast_result rc Registers (SelectCall.channel None)) pc next t.
Proof.
  intros base lf f st next links Program Ready Reach Replay Control Objects At Void Site Free Fit Empty Plan Ctx Framed State Back
    Chain Size Saved Heap Slots Lock Clear.
  pose proof Program as (V & Normal & Reads & Env).
  pose proof (continued _ _ _ _ _ _ t m Site Free) as Step. fold lf st next in Step.
  pose proof (located_core LinkedIR.E_boundary _ _ _ _ Step) as Open.
  pose proof (RootSaved.ready _ _ _ _ Ready) as G.
  pose proof (proj1 (PacketRoot.Generic.initial_call _ _ _ G)) as Fn.
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror G))) as Preserve.
  assert (Paid : History.paid w (lc_mem l) m).
  { split.
    - apply lifetime_ids_persists; [exact (free_res_lifetime _ _ _ _ Free)|].
      intros b obj Found. destruct (region_after _ _ _ _ _ Free Found) as [Same|(_ & _ & Same)]; eexists; exact Same.
    - intros caller locals Rows Spare. exact (SelectBank.free_spare _ _ _ _ _ Spare (free_res_lifetime _ _ _ _ Free)). }
  split; [exact Step|]. split; [exact Paid|]. split.
  { intro Spare. exact (SelectBank.free_spare _ _ _ _ _ Spare (free_res_lifetime _ _ _ _ Free)). }
  split.
  { destruct Reach as (fuel & init & first & Neg & Start & Path). exists fuel,init,first. split; [exact Neg|].
    split; [exact Start|eapply rt_trans; [exact Path|now apply rt_step]]. }
  split.
  { exact (open_replay_member _ _ _ _ _ _ V Normal Reads Env Fn Replay Open (proj1 Paid) Fit Empty). }
  split.
  { destruct Control as (_ & Locals & Fuel & _). split; [reflexivity|]. split; [exact Locals|]. split; [exact Fuel|intros; discriminate]. }
  destruct (here _ _ _ _ _ _ _ _ State) as (q & r & A & B & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A. rewrite Plan in A. injection A as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some r) in B. rewrite Ctx in B. injection B as <-.
  pose proof (RootRecovery.import_cut _ _ _ _ _ site st m Program Fn Reach (direct_at _ _ At)) as Cut.
  assert (Roots : resident w md c next t).
  { refine (RootRecovery.recover_roots w md c root l site st m t entry parent pl rc ls K ro arrays [] 0 (RootSaved.root _ _ _ _ Ready) _ (empty_locals _ _ _ next _ _ _ Objects) Plan Ctx Framed
      (body_frame _ _ _ _ _ Body) Chain Size Saved Heap Slots Lock _ (at_cut _ _ _ _ _ _ _ Cut)).
    - intros n Need Class Other. apply (proj2 (carry_pointer_member md ge c l next V Normal Reads Env Fn Reach Step eq_refl) n Need Class).
      unfold call_at in At. rewrite At,Void. easy.
    - intros. rewrite Void. easy. }
  assert (Pending : pending_result (active md parent next) rc None t).
  { split; [exact Clear|]. intro h. exists pl,rc. split; [exact Plan|]. split; [exact Ctx|]. exact (flags_body _ _ _ _ _ _ _ Body). }
  eapply conclude; [exact (resume_register _ a root ge (layout_of md) _ t rc None next Pending)|].
  intros dst last v (-> & -> & Active & Bytes & Map & BP). split; [reflexivity|]. split; [reflexivity|].
  split; [intros; now rewrite Bytes|]. split; [unfold PacketRoot.backed; rewrite Map; exact Back|]. split.
  - destruct (RootSaved.limits _ _ _ _ Ready) as (_ & Apart & _).
    destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & TLS).
    pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Ready)).
    destruct (RootSaved.root _ _ _ _ Ready) as (_ & (_ & _ & _ & _ & Thread & Limit & _) & _).
    eapply keep_frame_metadata; [|lia|exact State|exact Active|reflexivity|exact Map|reflexivity|intros x Away; now rewrite Bytes].
    intros x _. now rewrite Bytes,Map.
  - split; [|intro H; contradiction]. eapply RootRecovery.register_roots; [exact Preserve|exact Roots|intros; discriminate|exact Bytes|exact Map|exact BP].
Qed.
