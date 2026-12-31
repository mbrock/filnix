(** Allocating a local must leave every object the caller still
    needs within reach. We choose an unused address in the space
    the caller reserved, so no old [[root]] points there. *)
From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64AllocatedHome Amd64File Amd64AuditCompiler Located LocatedAllocation LocatedNeed Gimso
  SelectRep SelectDriver SelectCopy SelectFragment SelectInv SelectLiveness SelectRetained
  SelectLocalSpace SelectLocalRoots SelectForwardWindow SelectLocalBegin.
From Backend Require SelectRuntime SelectPollPath SelectForwardKeep LocatedReplay.
Import ListNotations.
Local Open Scope Z_scope.

Lemma grant w md ge c f st locals cs b j lead trail rest m fuel u x n base :
  let lo := layout_of md in let ins := lead ++ LocalAlloc x n :: trail ++ rest in
  let start := at_inst f st locals cs b ins j m fuel in
  let next := at_inst f st (put x (Some (new_id m base)) locals) cs b rest j (allocated m (local_req n) base) fuel in
  program_ok md ge -> SelectRuntime.ready w md c -> reached md ge c start -> LocatedReplay.replay md ge c start ->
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
  { eapply replay_local; [exact Program|exact Ready| |exact After].
    exact (proj1 (LocatedReplay.replay_grant _ _ _ _ _ _ (local_req n) base Valid Plain Reads Env Ready
      (replay_local _ _ _ _ _ _ _ Program Ready Replay Before) Step Fresh Pos Fit eq_refl)). }
  intros K ro [Old _].
  destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Before Old) as (_ & At & Roots).
  destruct (reached_ready _ _ _ _ _ Valid Plain Reads Env Ready At) as (_ & D & R).
  refine (proj2 (SelectForwardKeep.follow_body _ _ _ _ _ _ (Track (fun d => K d /\ d <> new_id m base) (handles K)) ro u Valid Plain Reads Env Ready _ After _)).
  - destruct At as (z & init & first & Neg & Initial & Prefix). exists z,init,first.
    split; [exact Neg|]. split; [exact Initial|eapply append_core; [exact Prefix|now apply rt_step]].
  - split.
    + intros y ptr Member Need Free Read d Slot. eapply old_home; [apply unused_id|].
      exact (Roots y ptr Member (LocatedNeed.carry _ _ _ _ _ _ R (LocatedLive.instr _ _ _ _ _) Need ltac:(intros [])) Free Read d Slot).
    + split; intros p q ptr [Win _]; destruct (before_window _ _ _ _ _ _ _ _ _ R Win) as [Bad|[Bad _]]; discriminate.
Qed.
