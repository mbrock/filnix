(** While an import runs, the caller's live pointers appear in the
    callee's list of saved [[root]] words. On return we recover the
    caller's own slots from the first link and leave the older links
    for the suspended calls. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  LocatedLive LocatedNeed Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv
  SelectRetained SelectFramed SelectProjection OpenIR OpenLocated OpenReplay SelectImportLive SelectImportResult.
From Backend Require SelectRuntime SelectForwardWindow.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectImportRoots LocatedCuts LocatedCoverage LocatedSlots LocatedSharedCaps SelectLiveness.
From Backend Require RootSaved ProviderRoot PacketRoot.
Corollary open_replay_import E md ge c l next site xs o :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  In (IFunc (call_function c)) md -> open_replay LinkedIR.E_boundary md ge c l ->
  open_lstep (LinkedIR.accepted E) ge (layout_of md) l next ->
  LinkedIR.accepted E ge site xs (lc_mem l) o (lc_mem next) ->
  open_lstep E ge (layout_of md) l next /\ open_lstep LinkedIR.E_boundary ge (layout_of md) l next /\
  open_replay LinkedIR.E_boundary md ge c next.
Proof.
  intros V Plain Reads Env Ready Old Move [_ Safe].
  assert (Ok : regions_ok (lc_mem l)) by exact (conj (proj1 Old) (proj1 (proj2 Old))).
  assert (Project : forall F : OpenIR.effect,
    (forall s args r m, LinkedIR.accepted E ge s args (lc_mem l) r m -> F ge s args (lc_mem l) r m) ->
    open_lstep F ge (layout_of md) l next).
  { intros F Sub. destruct Move; [now apply located_core|].
    eapply located_import; [eassumption|eassumption|eassumption|apply Sub; eassumption|eassumption..]. }
  split; [exact (Project E (fun _ _ _ _ h => proj1 h))|].
  pose proof (Project LinkedIR.E_boundary (fun _ _ _ _ h => proj2 h Ok)) as Step.
  destruct (Safe Ok) as [_ _ [Fit Empty] Keep _]. split; [exact Step|].
  exact (open_replay_member _ _ _ _ _ _ V Plain Reads Env Ready Old Step Keep Fit Empty).
Qed.
Lemma open_reached_live E md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> In (IFunc (call_function c)) md -> open_reached E md ge c l ->
  exists state, invariant needed (layout_of md) md state l /\ tracked md state /\ open_ir_reaches E ge c state.
Proof.
  intros V Plain Reads [G _] Ready (fuel & init & first & _ & Start & Path).
  rename Ready into M.
  destruct (open_allocated_run _ _ V Plain Reads _ _ _ _ _ _ _ G M Start _ Path) as (d & Run & Inv).
  destruct Start as (fr & st & Frame & _ & -> & _). exists d. split; [exact Inv|].
  split; [exact (open_history _ _ _ _ _ _ _ _ _ V Plain G M Frame Run)|now exists fr,fuel].
Qed.
Theorem import_pointer_history E md ge l next site :
  let lo := layout_of md in let fr := lc_frame l in let f := lf_fn fr in let last := lc_frame next in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  (exists state, invariant needed (layout_of md) md state l /\ tracked md state) -> open_site ge (config_of lo l) site ->
  open_lstep E ge lo l next -> lf_fn last = f /\
  forall n, needed f (lf_at last) n -> In (n,P) (function_temps f) ->
    ~ In n (result_names (site_result site)) -> needed f (lf_at fr) n /\
    read_temp (lo_place lo f) (lf_store last) n P = read_temp (lo_place lo f) (lf_store fr) n P.
Proof.
  intros lo fr f last V Plain Reads Env (state & Inv & History) Site Step. subst last f fr lo.
  destruct Env as [G _]. subst md.
  destruct (open_simulate _ _ _ _ _ V Plain Reads History Inv Step) as (d & Move & After).
  pose proof (source_site _ _ _ _ _ V Plain Reads Inv Site) as Source.
  destruct Move as [state d Core|state other xs o m' e Other Args Effect Bind].
  { pose proof (open_stuck _ _ _ Source). destruct Core; congruence. }
  destruct (site_instruction _ _ _ Source) as (_ & i & At & Kind).
  destruct (site_instruction _ _ _ Other) as (_ & j & Eq & _). rewrite At in Eq.
  injection Eq as Label Ins Rest Jump. subst j.
  assert (Defs : map fst (Validate.inst_temp_defs i) = result_names (site_result site))
    by (destruct Kind as [->|[q ->]]; [apply call_defs|apply raw_call_defs]).
  assert (Result : result_names (site_result site) = result_names (site_result other)).
  { rewrite <- Defs. destruct Other as [(_ & Eq' & _)|(_ & q & b & Eq' & _)]; rewrite At in Eq';
      injection Eq' as _ -> _ _; [apply call_defs|apply raw_call_defs]. }
  destruct Inv as [g old st ls why pt cs ds m fuel D M Stack R Cov A].
  cbn [fr_at c_frame] in At. subst pt.
  unfold resume_external in After. cbn [c_frame fr_fn fr_locals c_callers c_fuel] in After.
  inversion After as [g' old' st' ls' why' pt' cs' ds' m0 fuel0 D' M' Stack' R' Cov' B]; subst.
  cbn [lc_frame lf_at lf_fn lf_store c_frame fr_env] in *. split; [reflexivity|].
  intros n Live Class Old. rewrite Label,Rest,Jump in R,A |- *.
  assert (Prev : needed g (Exec (site_label other)
    (i :: site_rest other) (site_jump other)) n).
  { eapply carry; [exact R|apply instr|exact Live|now rewrite Defs]. }
  split; [exact Prev|]. rewrite Result in Old.
  rewrite <- (pointer_view _ _ st' n V M Class), <- (pointer_view _ _ st n V M Class).
  exact (eq_trans (eq_sym (B n (conj (needed_ready _ _ _ _ V M (Plain g M) Live _ R') Live)))
    (eq_trans (returned_env_other _ _ _ _ _ Bind Old)
      (A n (conj (needed_ready _ _ _ _ V M (Plain g M) Prev _ R) Prev)))).
Qed.
Lemma import_cut_history md l site st m :
  (exists state, invariant needed (layout_of md) md state l) ->
  invocation_at l site ->
  let fr := lc_frame (resume_at l site m st) in SelectForwardWindow.vacant (lf_fn fr) (lf_at fr).
Proof.
  intros (state & Inv) (i & At & Kind) fr.
  subst fr. destruct Inv as [g old src ls why pt cs ds mem fuel D M Stack R Cov A].
  cbn [config_of frame_of lc_frame c_frame lf_at fr_at] in At. subst pt.
  eapply SelectForwardWindow.helper_cut; [exact R|destruct Kind as [->|[q ->]]; discriminate].
Qed.

Theorem import_pointer E md ge c l next site :
  let lo := layout_of md in let fr := lc_frame l in let f := lf_fn fr in let last := lc_frame next in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  In (IFunc (call_function c)) md -> open_reached E md ge c l -> open_site ge (config_of lo l) site ->
  open_lstep E ge lo l next -> lf_fn last = f /\
  forall n, needed f (lf_at last) n -> In (n,P) (function_temps f) ->
    ~ In n (result_names (site_result site)) -> needed f (lf_at fr) n /\
    read_temp (lo_place lo f) (lf_store last) n P = read_temp (lo_place lo f) (lf_store fr) n P.
Proof.
  intros lo fr f last V Plain Reads Env Ready Reach.
  destruct (open_reached_live _ _ _ _ _ V Plain Reads Env Ready Reach) as (state & Inv & History & _).
  exact (import_pointer_history E md ge l next site V Plain Reads Env (ex_intro _ state (conj Inv History))).
Qed.
Lemma import_cut E md ge c l site st m :
  program_ok md ge -> In (IFunc (call_function c)) md -> open_reached E md ge c l ->
  invocation_at l site ->
  let fr := lc_frame (resume_at l site m st) in SelectForwardWindow.vacant (lf_fn fr) (lf_at fr).
Proof.
  intros (V & Plain & Reads & Env) Ready Reach.
  destruct (open_reached_live _ _ _ _ _ V Plain Reads Env Ready Reach) as (state & Inv & _).
  exact (import_cut_history md l site st m (ex_intro _ state Inv)).
Qed.
Theorem recover_roots w md c root l site st m t entry parent pl rc ls K ro arrays skip pop :
  let base := call_machine c in let f := lf_fn (lc_frame l) in let next := resume_at l site m st in
  let links := frame_link rc parent :: ls in
  ProviderRoot.root c root -> (forall n, needed f (lf_at (lc_frame next)) n -> In (n,P) (function_temps f) ->
    ~ In n (result_names (site_result site)) ->
    read_temp (lo_place (layout_of md) f) st n P = read_temp (lo_place (layout_of md) f) (lf_store (lc_frame l)) n P) ->
  local_roots w md c next t K ro ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame rc parent (SelectRelease.released pop (fun _ => false) t) -> chain md (call_machine root) (lc_callers l) parent t ls ->
  waiting_all w md K m ro t (lc_callers l) ls -> SelectRuntime.typed (projection md (waiting_calls l site) links base entry) w K m ro t ->
  retained_on w md c next t K ro arrays -> SelectMap.mapped_slots w base K m t ->
  SelectRuntime.lock_state w (bytes t) (tls base) = SelectRuntime.released ->
  (forall n, In (n,P) (function_temps f) -> ~ In n skip -> ~ In n (result_names (site_result site))) ->
  (demands w md K m ro t (lc_frame next) (get_reg S64 RBP t) skip -> current_demands skip w md c next t K ro) ->
  resident_with skip w md c next t.
Proof.
  intros base f next links (_ & (_ & _ & _ & _ & TLS0 & _ & Top0 & _) & _) ReadBack Locals Plan Ctx Framed Frame Chain Older Saved Heap Slots Lock Unique Finish.
  assert (First : waiting w md K m ro t (hd (lc_frame l,mkPending (site_result site) None) (waiting_calls l site)) (frame_link rc parent)).
  { intros q r A C n p Class Need Skip Read d Low. apply Saved.
    exists O,(resume_frame_at site (lc_frame l) (lf_store (lc_frame l))),(mkPending (site_result site) None),(frame_link rc parent),q,r,n,p,d. repeat split; assumption. }
  exists K,ro,arrays. split; [exact Heap|]. split; [exact Locals|]. split; [|split; [|exact (conj Slots Lock)]].
  - apply Finish. intros n p Class Need Old Read off Low.
    pose proof (Unique n Class Old) as Other.
    pose proof (ReadBack n Need Class Other) as Eq.
    pose proof (eq_trans (eq_sym Eq) Read) as Prior. pose proof (proj1 Frame) as BP.
    rewrite SelectRelease.released_reg in BP by discriminate. rewrite BP.
    replace (stack parent - 8) with (frame_link rc parent + cx_base (rc_cx rc)) by (unfold frame_link,at_slot; lia).
    exact (First _ _ Plan Ctx n p Class Need Other Prior off Low).
  - exists ls. split; [exact Older|]. intros _ q r A B. change (Abi.lower_function (Abi.module_symbols md) f = Some q) in A.
    rewrite Plan in A. injection A as <-. change (allocated_context (Abi.module_symbols md) f pl = Some r) in B.
    rewrite Ctx in B. injection B as <-. rewrite Framed.
    pose proof (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) as TLS.
    assert (Top : top_link base t = frame_link rc parent).
    { pose proof (frame_top _ _ _ Frame) as Top. rewrite Framed in Top. unfold top_link in *. fold base in TLS0. now rewrite TLS,TLS0,SelectRelease.released_bytes in Top. }
    pose proof (frame_parent _ _ _ Frame Framed) as Parent. rewrite SelectRelease.released_bytes in Parent.
    fold base. rewrite Top. unfold SelectRuntime.word_at. rewrite Parent. pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. replace (top_link (call_machine root) (call_machine root)) with (SelectRuntime.top base) in Prefix by (unfold top_link,base in *; rewrite TLS0; now symmetry). exact Prefix.
Qed.

(** A normal return lets the caller advance past the call. We use
    the same outcome and memory for the IR step and the machine moves.
    The last move restores every live [[root]], including aliases of
    the pointer result. *)

From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectRep SelectFile SelectFragment SelectStack SelectCall SelectDriver SelectInv SelectMoves SelectResult
  SelectRetained SelectProjection SelectInvoke OpenIR OpenLocated OpenReplay SelectImportLive SelectImportResult SelectImportRoots
  Amd64Xmm Amd64Asm SelectLanes SelectImportLane.
From Backend Require SelectRuntime SelectFramed SelectContext LocatedCuts LocatedNeed SelectLocalState.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectImportResume SelectMapLocal.
From Backend Require PacketRoot ProviderRoot RootSaved ColdOrigin SelectLocalHomes SelectMap.

Section Reg.
Context (w : SelectRuntime.world) (md : Syntax.module).
Lemma change_roots skip c l u next v : SelectRetained.preservation w md c ->
  SelectRetained.resident_with skip w md c l u -> lc_mem next = lc_mem l -> mapped v = mapped u -> private_change (call_machine c) u v ->
  lf_fn (lc_frame next) = lf_fn (lc_frame l) -> lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (forall K ro, SelectRuntime.metadata_kept w u v -> SelectLocalHomes.local_homes w md c l u K ro ->
    SelectLocalHomes.local_homes w md c next v K ro) ->
  (forall K ro, SelectRuntime.metadata_kept w u v -> SelectRetained.current_demands skip w md c l u K ro ->
    SelectRetained.caller_demands w md c l u K ro -> SelectRuntime.metadata_kept w (call_machine c) u ->
    SelectMap.mapped_slots w (call_machine c) K (lc_mem l) u -> SelectMap.mapped_slots w (call_machine c) K (lc_mem next) v /\
    SelectRetained.current_demands [] w md c next v K ro /\ SelectRetained.caller_demands w md c next v K ro) ->
  SelectRetained.resident w md c next v.
Proof.
  intros Ready (K & ro & arrays & Old & [Apart Homes] & Cells & Parents & Words & Free) Mem Map Private Fn Locals Local Update.
  destruct (SelectRetained.retained_change_by _ _ _ _ _ _ _ _ _ Ready Old Map Private)
    as [Hist Locks Caches Heap Data Meta Shadows Saved].
  assert (Keep : SelectRuntime.metadata_kept w u v).
  { exact (SelectRetained.private_metadata_by _ _ _ _ _ Ready Private). }
  destruct (Update K ro Keep Cells Parents (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Old) Words) as (Next & Current & Waiting).
  exists K,ro,arrays. split; [constructor; try rewrite Mem; try assumption|].
  split; [split; [unfold SelectRetained.excludes_locals; now rewrite Fn,Locals|now apply Local]|].
  split; [exact Current|]. split; [exact Waiting|]. split; [exact Next|].
  exact (eq_trans (proj2 (SelectRetained.entry_stable _ _ _ Ready _ _ _ (SelectRetained.history_at _ _ _ _ _ _ _ _ Old) Private)) Free).
Qed.
Lemma register_roots c l u v : SelectRetained.preservation w md c -> SelectRetained.resident w md c l u ->
  (forall b, lf_at (lc_frame l) = Enter b None -> lc_callers l = [] \/
    forall K ro, SelectRuntime.metadata_kept w u v ->
      SelectRetained.incoming_roots w md K (lc_mem l) ro u (lc_frame l) ->
      SelectRetained.incoming_roots w md K (lc_mem l) ro v (lc_frame l)) ->
  bytes v = bytes u -> mapped v = mapped u -> get_reg S64 RBP v = get_reg S64 RBP u ->
  SelectRetained.resident w md c l v.
Proof.
  intros Ready Roots Outside Bytes Map BP. eapply change_roots; [exact Ready|exact Roots|reflexivity|exact Map|intros x _; now rewrite Bytes,Map|reflexivity|reflexivity| |].
  { intros K ro Meta Homes pl rc P C F x n b obj root Member At Test X i I. rewrite Bytes,BP.
    eapply SelectRetained.home_change; [exact (Homes _ _ P C F _ _ _ _ _ Member At Test X i I)|reflexivity|auto|auto|auto|exact Meta]. }
  intros K ro Meta [Current Forward] Parents _ Words. split; [exact (same_words _ _ _ _ _ _ Bytes Map Words)|].
  assert (Move : forall fr bp skip, SelectRetained.demands w md K (lc_mem l) ro u fr bp skip ->
    SelectRetained.demands w md K (lc_mem l) ro v fr bp skip).
  { intros fr bp skip Old n p Class Need Not Read off Slot. unfold SelectRuntime.word_at. rewrite Bytes.
    eapply SelectRetained.home_change; [exact (Old n p Class Need Not Read off Slot)|reflexivity|auto|auto|auto|exact Meta]. }
  assert (Links : forall ls tail head, linked_prefix u tail head ls -> linked_prefix v tail head ls).
  { induction ls; intros tail head H; [exact H|]. simpl in *. rewrite Bytes. intuition. }
  enough (SelectRetained.active_demands w md c l v K ro /\ SelectRetained.caller_demands w md c l v K ro)
    as [Live Older] by (split; [split; [exact Live|unfold SelectForwardWindow.forward_roots; now rewrite Bytes,BP]|exact Older]).
  unfold SelectRetained.active_demands,SelectRetained.caller_demands,SelectRetained.suspended_demands in *.
  rewrite BP. unfold top_link,SelectRuntime.word_at in *. rewrite Bytes.
  destruct (lf_at _) as [|b [p|]|]; split; try assumption; try now apply Move.
  all: try solve [destruct (Outside b eq_refl) as [Empty|Keep];
    [rewrite Empty in Current |- *; exact Current|destruct (lc_callers l); [exact Current|now apply Keep]]].
  all: destruct Parents as (ls & All & Tail); exists ls; split; [exact (SelectRest.waiting_bytes _ _ _ _ _ _ _ _ _ Bytes Meta All)|].
  all: try exact (Links _ _ _ Tail); intros; apply Links; eauto.
Qed.
End Reg.
