(** The two words need separate checks when their
    addresses differ. We identify the result of each
    pass that reuses the checks at the original widths.
    The scheduler can widen a check, so we describe its
    input separately. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Regs Checks Compile Amd64Compiled
  Amd64Patch Amd64Overlay Amd64OverlayPipeline Amd64OverlayFinal
  Amd64TwinWords Amd64TwinValid Amd64TwinReuse Amd64TwinRenew Amd64TwinNarrow.
From Backend Require CheckRenew CheckGuard CheckHoist HalfCheck Schedule.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition original_widths mode := mode <> CMReference /\ mode <> CMSchedule.

Definition saved_bound mode d : option bound :=
  match mode with
  | CMHalf | CMCombined | CMHull | CMGetter | CMExtended => Some (other_bound d)
  | _ => None
  end.

Theorem two_checks mode x d y ws :
  original_widths mode ->
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  optimized_stores mode x d (twin_changes y ws) =
    twin_module x d y (saved_bound mode d) ws.
Proof.
  intros [Reuse Width] Fits Apart. unfold optimized_stores.
  destruct mode; try contradiction.
  all: cbv beta iota zeta delta [checks_module combined_module forwarded_module renewed_module reused_module saved_bound];
       rewrite twin_reused by exact Apart.
  all: try reflexivity.
  all: unfold twin_module;
       cbn [CheckRenew.renew_checks_module CheckRenew.renew_checks_item map];
       rewrite twin_renewed by exact Apart.
  all: try reflexivity.
  all: cbn [HalfCheck.half_checks_module HalfCheck.half_checks_item
            CheckGuard.guard_checks_module CheckGuard.guard_checks_item
            CheckHoist.hoist_checks_module CheckHoist.hoist_checks_item map].
  all: first [rewrite twin_guard | rewrite twin_hoist | rewrite twin_half by assumption];
       reflexivity.
Qed.

Lemma scheduled_twins x d y ws :
  d <> 0 ->
  optimized_stores CMSchedule x d (twin_changes y ws) =
    Schedule.schedule_checks_module (twin_module x d y None ws).
Proof.
  intro Apart. unfold optimized_stores.
  cbv beta iota zeta delta [checks_module renewed_module reused_module].
  rewrite twin_reused by exact Apart.
  unfold twin_module. cbn [CheckRenew.renew_checks_module CheckRenew.renew_checks_item map].
  rewrite twin_renewed by exact Apart. reflexivity.
Qed.

(** ## The choice that validation permits

    We recover the permitted direction of a half check
    from validation alone. Conversely the actual compiler
    produces a valid example of each permitted form for
    every input in the family. *)

Lemma justified_direction d side :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  justified_second d side <-> side = None \/ side = Some (other_bound d).
Proof.
  intros Fits Apart. destruct side as [b|]; [|cbn; tauto].
  unfold justified_second, other_bound. rewrite known_word by exact Fits.
  destruct b, (d <? 0) eqn:S; rewrite Z.leb_le.
  all: first [apply Z.ltb_lt in S|apply Z.ltb_ge in S].
  all: split; [intro B; first [right; reflexivity | lia]|intros [E|E]; first [discriminate|lia]].
Qed.

Lemma two_valid mode x d y ws :
  original_widths mode ->
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  valid (twin_module x d y (saved_bound mode d) ws) = Some true.
Proof.
  intros Mode Fits Apart.
  rewrite <- (two_checks mode x d y ws Mode Fits Apart).
  exact (proj1 (proj2 (ordinary_pipeline mode x d (twin_changes y ws)))).
Qed.

Theorem twin_valid_iff x d y side ws :
  -2147483648 <= d <= 2147483647 -> d <> 0 ->
  valid (twin_module x d y side ws) = Some true <->
    side = None \/ side = Some (other_bound d).
Proof.
  intros Fits Apart. split.
  - intro Valid. apply (proj1 (justified_direction d side Fits Apart)).
    exact (twin_justified _ _ _ _ _ Fits Valid).
  - intros [E|E]; subst side.
    + exact (two_valid CMReuse x d y ws ltac:(split; discriminate) Fits Apart).
    + exact (two_valid CMHalf x d y ws ltac:(split; discriminate) Fits Apart).
Qed.

Lemma zero_offset y ws : Forall (contained 0) (twin_changes y ws).
Proof.
  unfold twin_changes, changes. constructor.
  - unfold contained, inside. change (0 <= 0 /\ 0 + 8 <= 8). lia.
  - rewrite Forall_map. apply Forall_forall. intros [to v] _.
    destruct to; change (0 <= 0 /\ 0 + 8 <= 8); lia.
Qed.
