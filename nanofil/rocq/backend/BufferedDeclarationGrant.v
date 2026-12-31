(** Allocating a local must leave every object the caller still
    needs within reach. We choose an unused address in the space
    the caller reserved, so no old [[root]] points there. *)
From Backend Require BufferedBase BufferedSegment BufferedAdvance FixedPublic FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved BufferedLet.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AllocatedHome Amd64File Amd64AuditCompiler Located LocatedAllocation LocatedNeed Gimso
  SelectRep SelectDriver SelectCopy SelectFragment SelectInv SelectLiveness SelectRetained
  SelectLocalSpace SelectLocalRoots SelectForwardWindow SelectLocalBegin.
From Backend Require SelectRuntime SelectForwardKeep LocatedReplay RootLocalReturn RootPush PacketRoot OpenReplay.
Import ListNotations.
Local Open Scope Z_scope.

Lemma grant w md ge c f st locals cs b j lead trail rest m fuel u x n base :
  let lo := layout_of md in let ins := lead ++ LocalAlloc x n :: trail ++ rest in
  let start := at_inst f st locals cs b ins j m fuel in
  let next := at_inst f st (put x (Some (new_id m base)) locals) cs b rest j (allocated m (local_req n) base) fuel in
  program_ok md ge -> In (IFunc (call_function c)) md -> reached md ge c start -> LocatedReplay.replay md ge c start ->
  Fuse.prepared_insts lead = [] -> Fuse.prepared_insts trail = [] ->
  lookup x locals = Some None -> 0 <= n -> room (base,snd (SelectRuntime.local_space w)) m (budget ((x,n)::SelectLocalPrefix.declarations rest)) ->
  fresh m (local_req n) base /\ room (base+stride n,snd (SelectRuntime.local_space w)) (lc_mem next) (budget (SelectLocalPrefix.declarations rest)) /\
  lreachable ge lo start next /\ reached md ge c next /\ LocatedReplay.replay md ge c next /\
  forall K ro, body_demands w md start u K ro -> body_demands w md next u (Track (fun d => K d /\ d <> new_id m base) (handles K)) ro.
Proof.
  intros lo ins start next Program Ready Path Replay Lead Trail Pending Pos Room.
  pose proof Program as (Valid & Plain & Reads & Env).
  pose proof (local_locations ge lo [] f st locals cs b lead (LocalAlloc x n :: trail ++ rest) j m fuel Lead) as Before.
  destruct (begin_local ge lo f st locals cs b (trail ++ rest) j m fuel x n base _ _ Pending Pos Room) as (Step & Fresh & Fit & Space).
  pose proof (local_locations ge lo [] f st (put x (Some (new_id m base)) locals) cs b trail rest j (allocated m (local_req n) base) fuel Trail) as After.
  pose proof (local_run _ _ _ _ _ Before) as A. pose proof (local_run _ _ _ _ _ After) as B.
  assert (Run : lreachable ge lo start next) by (eapply rt_trans; [exact A|eapply rt_trans; [apply rt_step; exact Step|exact B]]).
  split; [exact Fresh|]. split; [exact Space|]. split; [exact Run|]. split.
  { destruct Path as (z & init & first & Neg & Initial & Prefix). exists z,init,first.
    split; [exact Neg|]. split; [exact Initial|eapply append_core; eassumption]. }
  split.
  { pose proof (RootLocalReturn.replay_steps _ _ _ _ _ Program Ready Replay Before) as Old.
    destruct (OpenIR.grant_bounds m (local_req n) base (conj (proj1 Old) (proj1 (proj2 Old))) Fresh ltac:(lia) Fit) as [Bounds Empty].
    refine (RootLocalReturn.replay_steps _ _ _ _ _ Program Ready _ After).
    exact (OpenReplay.open_replay_member _ _ _ _ _ _ Valid Plain Reads Env Ready Old
      (OpenLocated.located_core _ _ _ _ _ Step) (Identity.allocated_persists m (local_req n) base) Bounds Empty). }
  intros K ro Old.
  destruct (SelectForwardKeep.follow_body_member _ _ _ _ _ _ K ro u Valid Plain Reads Env Ready Path Before Old) as (At & Roots & _).
  destruct (RootPush.reached_ready _ _ _ _ Valid Plain Reads Env Ready At) as (_ & D & R).
  refine (proj2 (SelectForwardKeep.follow_body_member _ _ _ _ _ _ (Track (fun d => K d /\ d <> new_id m base) (handles K)) ro u Valid Plain Reads Env Ready _ After _)).
  - destruct At as (z & init & first & Neg & Initial & Prefix). exists z,init,first.
    split; [exact Neg|]. split; [exact Initial|eapply append_core; [exact Prefix|now apply rt_step]].
  - split.
    + intros y ptr Member Need Free Read d Slot. eapply old_home; [apply unused_id|].
      exact (Roots y ptr Member (LocatedNeed.carry _ _ _ _ _ _ R (LocatedLive.instr _ _ _ _ _) Need ltac:(intros [])) Free Read d Slot).
    + split; intros p q ptr [Win _]; destruct (before_window _ _ _ _ _ _ _ _ _ R Win) as [Bad|[Bad _]]; discriminate.
Qed.

(** The public call supplies the space for this local. The collector
    can retain the old heap because no earlier object has the new name. *)
Lemma retain w md c l next v K ro arrays base n :
  BufferedBase.ready w md c -> local_objects (call_function c) <> nil \/ SelectRuntime.nested md ->
  local_change (SelectRuntime.local_space w) (lc_mem l) (lc_mem next) ->
  lc_mem next = allocated (lc_mem l) (local_req n) base ->
  object_region (new_id (lc_mem l) base) (m_regions (lc_mem l)) = None ->
  fresh (lc_mem l) (local_req n) base -> Runtime.freed_empty (m_regions (lc_mem l)) ->
  retained_on w md c l v K ro arrays ->
  retained_on w md c next v (Track (fun b => K b /\ b <> new_id (lc_mem l) base) (handles K)) ro arrays.
Proof.
  intros Ready Locals Change Eq Free Fresh Empty [History Lock Cache Heap Data Apart Shadows Meta Outside Hidden].
  constructor; try assumption.
  - exact (SelectRuntime.local_stable _ _ _ (BufferedBase.locals _ _ _ Ready) Locals v _ _ History Change).
  - rewrite Eq. intros t Map Private. eapply old_heap; [exact Free|exact Fresh|exact Empty|now apply Heap].
  - rewrite Eq. now apply old_cache.
  - rewrite Eq. now apply old_protected.
  - rewrite Eq. now apply old_shadows.
  - destruct Outside as [Bytes Slots Sep Links Pins Rows Handles]. rewrite Eq. constructor; try assumption.
    + intros p cap At. apply old_home; [exact Free|now apply Slots].
    + intros x X. split; [exact (proj1 (Sep x X))|]. intros b obj B Found. destruct (proj2 (Sep x X) b obj (proj1 B) (known _ _ n K b obj B Found)) as (Out & Array & Boxes).
      split; [exact Out|]. split; [exact Array|]. intros a q Box. apply (Boxes a q). exact (old_box _ _ n K _ _ _ _ _ B Box).
    + intros i Pin. destruct (Pins _ Pin) as [I [obj At]]. split; [split; [exact I|congruence]|].
      exists obj. exact (proj1 (old_region _ _ n Free _ _ At)).
    + intros b B [Old _]. exact (Rows b B Old).
  - rewrite Eq. intros b B. destruct (Hidden _ B) as [e F]. exists e. exact (proj1 (old_region _ _ n Free _ _ F)).
Qed.
