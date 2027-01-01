(** A named variadic call returns through two extra frames. The
    caller releases its original packet, whose size can differ from
    the packet that the private body received. The old frame map
    still describes the caller's [[root]] slots. *)
From Backend Require BufferedBuffer BufferedLane BufferedResume BufferedReturnRoots BufferedTransport BufferedCopy.
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLoan BufferedPins BufferedLet BufferedScan BufferedBase BufferedSegment BufferedAdvance FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved.
From Backend Require BufferedOrigin.

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Steps.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64AllocatedHome Amd64Flow Amd64ProcedureLoop Amd64StaticUsesLines Amd64File Amd64AuditCompiler
  Located LocatedAllocation Gimso SelectRep SelectStack SelectCall SelectReturn SelectDriver SelectInv
  SelectFile SelectFragment SelectMoves SelectRelease SelectAdapterStep SelectThunkBind.
From Nanofil Require Machine.
From Backend Require SelectReleaseLocals SelectContext SelectReserved SelectEndLocals SelectAuxCut.
From Backend Require SelectRuntime SelectResult SelectForwardTrace SelectRetained LocatedReplay.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require RootSaved RootCarry RootResume RootBuffer RootBind RootLane RootTransport AdapterCases AdapterExit PacketRoot RootDelivery ImageOrigin ProviderRoot SelectThunkFinish RootLocalReturn.
Section Finish.
Context {how : BufferedOrigin.binding}.
Context (E : OpenIR.effect)
  (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a)
  (c root : function_call) (start : lconfig) (pc : nat) (s parent before u entry mid : machine) (rc : rctx)
  (lf : lframe) (cs : list (lframe * pending)) (prior m : Memory.mem) (locals : list (name * option oid)) (fuel : Z)
  (f : func) (st : store) (b : name) (j : jump) (d : SelectResult.destination)
  (outgoing alloc drop : Z) (links ls : list Z).
Let outer := call_machine root.
Let lo := layout_of md.
Let pd := mkPending (SelectResult.result_binding rc d) None.
Let fr := mkLFrame f st locals None (Exec b [] j).
Let l := mkLConfig fr ((lf,pd)::cs) prior fuel.
Let run := run_by (BufferedTransport.local route) (OutsideStep:=E) FileCall.owned (fun _ => BufferedBase.checked E w ge c) ge lo (cuts os md) (fun _ => BufferedBase.either w md os a how E ge route c c) root.

Theorem finish_thunk K ro arrays resume v x cap lw :
  invalidate_locals locals prior = Some m -> SelectReleaseLocals.released_locals K prior m -> SelectEndLocals.returned_rows w ((lf,pd)::cs) prior m -> SelectRuntime.represents_memory w u m ->
  balance w true c lf cs m ->
  BufferedOrigin.buffered c = true -> BufferedInvoke.indexed (how:=how) w md os a ge root E route c start pc u ->
  local_path ge lo [] start l -> SelectRetained.retained_on w md c l u K ro arrays ->
  SelectRetained.waiting_all w md K prior ro u ((lf,pd)::cs) links ->
  SelectMapLocal.return_map w K prior (call_machine c) s u -> SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  chain md outer ((lf,pd)::cs) s u links -> callers_linked w outer s u -> SelectRuntime.word_at u (tls s) = limit s ->
  stack outer + 8 <= tls s \/ tls s + 24 <= stack s -> limit outer - stack_slack <= stack s + 8 ->
  saved_locals md c lf cs -> saved_continuation md os a entry outgoing lf cs m fuel rc (SelectImportLane.General d) resume ->
  thunk_link md outer cs parent before ls rc entry mid s outgoing alloc drop ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> backed root before -> frame_ready (mkLConfig lf cs m fuel) ->
  active_frame w md os a root parent (mkLConfig lf cs m fuel) before -> fn_ret f = SelectResult.result_type rc d ->
  body_value ge (view (lo_place lo f) st) f j x cap -> SelectRuntime.home_lower w K prior ro u lw cap ->
  (forall p, p < tls s + 16 \/ tls s + 24 <= p -> ~ cc outer p -> bytes v p = bytes u p) ->
  mapped v = mapped u -> top_link s v = top_link s s -> get_reg S64 RBP v = get_reg S64 RBP entry ->
  stack v = wrap S64 (stack entry + 8) ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) entry) ->
  get_reg S64 RAX v = 0 -> (d <> SelectResult.Plain None -> get_reg S64 RDX v = x) ->
  (forall n, d = SelectResult.Pair n -> get_reg S64 RCX v = lw) ->
  exists next, lreachable ge lo l next /\ run (cuts os md resume) next resume v.
Proof.
  intros Pop Gone Rows History Bank Test Now Local Roots Waiting Slots Free Chain Child Limit Apart Low
    Objects Saved (Susp & Head & Mem & Out & Alloc & Drop & Amount & Pos & Nonneg & _) Framed NZ Back Control Old Ret Value Root
    Agree Same Top BP SP Regs Clear Data Shadow.
  pose proof (proj1 Now) as [Facts _ _ Program Path _ Map Exit _ _ _ _ _].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Exit) as Ready.
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as Pair.
  pose proof Pair as (_ & _ & TLS0 & _).
  pose proof (BufferedBase.prior _ _ _ _ Ready) as Survive.
  assert (Reach : reached md ge c l).
  { destruct Path as (n & init & first & Neg & Start & Path). exists n,init,first. split; [exact Neg|].
    split; [exact Start|eapply append_core; [exact Path|exact (local_run _ _ _ _ _ Local)]]. }
  pose proof (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Ready)) as Entry.
  assert (BackU : backed root u).
  { apply (BufferedPins.backing _ _ _ _ Ready). exact Map. }
  pose proof Program as (Valid & Plain & Reads & Env).
  pose proof Saved as (Done & Suffix & Window & Site & Point & _ & Room & Floor & pl & Plan & Ctx & Home).
  pose proof Susp as (Tail & _ & _ & Snapshot & _ & TLS & Link & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & Thread).
  destruct (chain_bounds _ _ _ _ _ _ Tail) as (_ & _ & Parent).
  destruct (here _ _ _ _ _ _ _ _ Old) as (p & q & A & B & Body). cbn [lc_frame lf_fn] in A,B.
  rewrite Plan in A. injection A as <-. rewrite Ctx in B. injection B as <-.
  assert (Private : private_change outer u v).
  { intros p Away. split; [apply Agree; [rewrite Thread; lia|tauto]|now rewrite Same]. }
  assert (Stack : forall p, stack s + 8 <= p < stack outer + 8 -> bytes v p = bytes u p).
  { intros p P. apply Agree; [lia|]. intro In. exact (proj2 (proj2 (BufferedBuffer.space _ _ _ _ Ready) p In) ltac:(fold outer; lia)). }
  set (t := released outgoing (fun _ => false) v).
  assert (TopEntry : top_link entry v = top_link entry entry).
  { assert (Eq : tls s = tls parent) by congruence. unfold top_link in *. now rewrite TLS,<- Eq,Top,Eq,Head,<- Link. }
  assert (Fresh : body (lo_place lo (lf_fn lf)) rc parent (refresh (lf_store lf) t) t).
  { enough (chain md outer cs parent t ls /\ homes (lo_place lo (lf_fn lf)) rc parent (refresh (lf_store lf) t) t /\ frame rc parent t)
      by (destruct H as (_ & Homes & Frame); now constructor).
    refine (pop_frame md outer lf cs entry t parent ls pl rc before s Susp _ Plan Ctx Body _ _ _ _).
    - intros p P. unfold t. rewrite released_bytes,Stack by lia. apply (suspended_stack _ _ _ _ _ _ _ _ Chain). lia.
    - unfold t. now rewrite released_reg by easy.
    - unfold t,top_link. now rewrite released_bytes.
    - intros r R. unfold t. rewrite released_reg by (destruct r; discriminate). now apply Regs.
    - unfold t. rewrite released_reg,BP by easy. apply (released_floor _ _ _ _ _ Pos SP Floor).
      rewrite <- Floor,Out. apply get_reg_range. }
  assert (Current : active_frame w md os a root parent (mkLConfig (with_store lf (refresh (lf_store lf) t)) cs m fuel) t).
  { refine (restore_frame w md os a root s parent before lf cs m fuel rc pl ls u t _ pd links entry Chain _ _ Susp
      ltac:(lia) ltac:(congruence) _ Plan Ctx Framed NZ Back _ _ Old _).
    - apply (BufferedBuffer.links _ _ _ _ Ready _ _ _ Survive Child); unfold t; [unfold private_change; rewrite released_bytes,released_map; exact Private|exact Low|now rewrite released_bytes].
    - rewrite <- Limit. apply read_at_agree. intros i I. cbn in I. unfold t. rewrite released_bytes. apply Agree; [lia|unfold cc,cc_at; lia].
    - intros p P. now rewrite Mem,Snapshot by assumption.
    - unfold backed,t. rewrite released_map,Same. exact BackU.
    - unfold t. now rewrite released_bytes.
    - exists pl,rc. auto. }
  pose proof (SelectForwardTrace.caller_cut_member _ _ _ _ _ _ _ _ _ Valid Plain Reads Env Entry Reach) as Empty.
  destruct (RootBind.thunk_bind_with w md os a ge root parent entry rc lf cs m fuel f st b j outgoing resume v (fun _ => false) d x cap
    ltac:(intros; eapply BufferedLane.keep_private; [exact Ready|eassumption|eassumption|reflexivity|eassumption|reflexivity|assumption]) Saved Control Empty Current Ret Value Clear Data) as (out & BoundStep & Phase & Read).
  set (next := mkLConfig (with_store lf out) cs m fuel).
  pose proof (SelectThunkFinish.pop_step ge lo f st locals b j lf pd cs prior m fuel out x cap Pop Value BoundStep) as Step.
  destruct (SelectThunkFinish.pop_roots w md c fr _ prior m fuel u K ro arrays links Gone Rows History Roots Waiting) as (Older & Held & Grow).
  exists next. split; [now apply rt_step|].
  assert (Cut : cuts os md resume = true).
  { destruct Suffix as (y & Y & InR & _). apply existsb_exists. exists y. split; [exact Y|].
    apply existsb_exists. exists resume. split; [now right|apply Nat.eqb_refl]. }
  rewrite Cut. apply as_tree, SelectRun.leaf. split; [reflexivity|]. split; [exact Site|].
  enough (Both : SelectRetained.resident_with (pending_names d) w md c next v /\ SelectLocalState.live w md c next v).
  { assert (Pending : BufferedCut.phase_at w md os a (pending_names d) c root next resume v).
    { destruct d as [dst|n]; [|exact Phase]. right. split; [exact Suffix|]. split; [exact Control|].
      exists rc,(SelectImportLane.General (SelectResult.Plain dst)),outgoing. exact (conj Room (conj Window Phase)). }
    pose proof (BufferedResume.resume w md os a ge E route c root start pc u l lf cs m fuel out v resume (pending_names d) locals K
      Test Now Local Step Pop Gone Bank Private ltac:(unfold FixedSender.backed; rewrite Same; exact Map) Control Pending (proj1 Both) (proj2 Both)) as Done0.
    destruct d as [dst|n]; [left; now exists root|right; now exists n,root]. }
  refine (BufferedReturnRoots.adapter_return_roots w md ge root c s parent u v rc pl pd (pending_names d) lf cs m fuel out fr K ro arrays links
      Valid Plain Reads Env Ready Reach Step Chain Older Held _ Free Objects Bank Plan Ctx Framed _ Point _ (eq_trans Parent TLS0) Apart Same (BufferedLoan.private _ _ _ _ Pair Private) Stack
      (ex_intro _ t (conj (body_frame _ _ _ _ _ Fresh) (conj (released_bytes _ _ _) (released_reg _ _ _ S64 RBP ltac:(discriminate))))) _).
    + intros New Meta. apply Grow. exact (BufferedBuffer.slots _ _ _ _ Ready _ _ _ _ _ (proj1 (chain_bounds _ _ _ _ _ _ Chain)) Slots Same Agree New Meta).
    + destruct d as [[n|]|n]; [|intros ? ? ? []|intros; assumption].
      destruct Home as (_ & Only & _). intros y Class _ [Eq|[]]. subst y. specialize (Only _ Class). destruct (temp_is_w _ _); discriminate.
    + unfold top_link at 1. rewrite Thread,<- Parent. rewrite (frame_top _ _ _ (body_frame _ _ _ _ _ Body)),Framed in Head. exact Head.
    + intros Meta Active. destruct d as [n|n].
      * apply SelectRetained.at_cut; [exact Empty|]. apply (in_body w md c next v K ro (fun n => Point n None)). exact Active.
      * split; [exact Active|]. eexists. split; [exact Read|]. rewrite (Shadow n eq_refl).
        eapply SelectRetained.home_change; [exact (SelectReleaseLocals.home Gone _ _ _ _ _ Root)|reflexivity|auto|auto|auto|exact Meta].
Qed.
End Finish.
