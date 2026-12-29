(** Adding an offset to a pointer changes the address we check, but
    it cannot give us permission to read a different object. We trace
    the access back to the original pointer even when the compiler
    combines the addition and the [[check]] in one [[flight]]. *)

From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Fuse Amd64Word Located LocatedAllocation
  SelectFragment SelectCompare SelectWindows SelectAccessSource SelectAccessStep SelectAccessSetup SelectLiveness.
Import ListNotations.
Local Open Scope Z_scope.

Definition access_flight p d z := Flight d Add [FAddress (Tmp p); FValue z] (LowerOf (Tmp p)).

Definition prefix_code p d delta locs tail := match delta with
  | Some z => access_flight p d z :: locs ++ tail
  | None => tail
  end.

Definition offset_value ge env delta amount := match delta with
  | None => amount = 0
  | Some z => value_x ge env L z = Some (WInt (wrap S64 amount)) end.

Definition folded pm p d (delta : option value) := match delta with
  | Some _ => In (d,P) (pm_temps pm) /\ (forall k, In (d,k) (pm_temps pm) -> k = P) /\
      pm_home pm d = HGhost d false /\ pm_lower pm d = HGhost d true
  | None => d = p
  end.

Lemma ghosts_trans st mid last : only_ghosts st mid -> only_ghosts mid last -> only_ghosts st last.
Proof.
  intros (A & R & S) (B & T & U). split.
  - intros h cap Cell Nonnull. destruct (B _ _ Cell Nonnull) as [src Old]. exact (A _ _ Old Nonnull).
  - split; intro i; [now rewrite T|now rewrite U].
Qed.

(** Failure ends at the check itself. Success reaches the raw
    access with a proof of the address that the processor checked. *)
Theorem access_path ge lo f st locals cs b gap locs rest j m fuel p d delta amount q x cap n r al result :
  let pm := lo_place lo f in let addr := raw_address x amount in
  let check := Let q A (Check 0 n r al) [Tmp d] in
  let l := cursor f st locals cs b (prefix_code p d delta gap (check :: locs ++ rest)) j m fuel in
  offset_value ge (view pm st) delta amount -> prepared_insts gap = [] -> prepared_insts locs = [] -> folded pm p d delta ->
  lookup p (view pm st) = Some (WPtr (mkPtr x cap)) -> st (pm_lower pm p) = CCap cap ->
  raw_address x 0 = x -> 0 < n -> In (q,A) (pm_temps pm) ->
  (forall k, In (q,k) (pm_temps pm) -> k = A) -> pm_home pm q = HGhost q false ->
  pm_temps pm = function_temps f -> access_res m addr cap n r al = Some result ->
  match result with
  | RVal _ => exists last, local_path ge lo [] l (cursor f last locals cs b rest j m fuel) /\
      only_ghosts st last /\ lookup q (view pm last) = Some (WPtr (mkPtr addr cap))
  | RTrap why => exists last, lreachable ge lo l last /\ lc_mem last = m /\ lfinal ge lo last (Trap why)
  | RUnchecked _ => True
  end.
Proof.
  intros pm addr check l Offset Gap Skip Fold Input Lower Exact Size Member Unique Ghost Inventory Answer.
  assert (Prefix : exists mid, local_path ge lo [] l (cursor f mid locals cs b (check :: locs ++ rest) j m fuel) /\
    only_ghosts st mid /\ lookup d (view pm mid) = Some (WPtr (mkPtr addr cap))).
  { destruct delta as [z|].
    - destruct Fold as (D & U & H & L).
      destruct (flight_binding ge lo f st locals cs b (gap ++ check :: locs ++ rest) j m fuel p d z amount x cap
        Offset Input Lower D U H L) as (mid & Step & Keep & Read).
      exists mid. split; [|now split]. eapply rt_trans; [|exact (local_locations ge lo [] f mid locals cs b gap _ j m fuel Gap)].
      apply rt_step. split; [exact Step|]. split; [reflexivity|]. intros name _ [<-|[]] off Slot.
      change (pm_lower pm d = HSlot off) in Slot. congruence.
    - cbn [folded] in Fold. subst d. exists st. split; [apply rt_refl|].
      split; [split; [intros h a Cell _; now exists h|now split]|]. unfold addr. cbn [offset_value] in Offset. now rewrite Offset,Exact. }
  destruct Prefix as (mid & Reach & Keep & Read).
  assert (Fits : raw_address addr 0 = addr).
  { unfold addr,raw_address. rewrite Z.add_0_r. apply Z.mod_mod. discriminate. }
  pose proof (check_binding ge lo f mid locals cs b (locs ++ rest) j m fuel d q addr cap n r al result
    Read Fits Size Member Unique Ghost Answer) as Test.
  destruct result as [[]|why|why]; [|eexists; split; [exact (local_run _ _ _ _ _ Reach)|now split]|exact I].
  destruct Test as (last & Step & More & Value). exists last. split.
  - eapply rt_trans; [exact Reach|]. eapply rt_trans; [|exact (local_locations ge lo [] f last locals cs b locs rest j m fuel Skip)].
    apply rt_step. split; [exact Step|]. split; [reflexivity|]. intros name Class [<-|[]].
    rewrite Inventory in Unique. specialize (Unique _ Class). discriminate.
  - split; [eapply ghosts_trans; eassumption|exact Value].
Qed.
