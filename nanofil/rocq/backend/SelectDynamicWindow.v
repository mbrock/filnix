(** The generic call returns inside the same instruction. The fast
    return is the only cut before the next instruction, so the caller
    runs the entire generic result copy before it resumes the IR. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Text Plan Layout Regs Emit Amd64ProcedureLoop Amd64Labels
  Amd64StaticUsesLines Amd64Survives Amd64AuditCompiler Amd64Compiled Amd64LoopGuard
  SelectLayout SelectDriver SelectWindows SelectRoutes SelectExternal SelectDynamicForm.
From Backend Require SelectAdapterCall SelectGenericSetup.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma slow_window os md x fast result b idx args d :
  let code := output_lines os in let rc := context x in let pc := start os x in
  let slow := slow_lines rc b idx args d in let generic := local_label (rc_cx rc) b (decimal idx) "generic" in
  let first := pc + length fast + length result + 2 in let setup := SelectGenericSetup.setup rc args in
  let last := S (first + length setup) in let tail := return_lines rc b idx d in
  force_pieces (module_code_allocated md) = Some os -> unique_labels code = true -> In x (items md) ->
  emitted x = fast ++ result ++ slow -> forallb (uninterrupted runtime_name) slow = true ->
  placed_at code pc (emitted x) ->
  label_pc code generic = Some first /\ placed_at code first (setup ++ [SelectAdapterCall.generic_line]) /\
  placed_at code last tail /\ last < length code /\ finish os x = last + length tail /\
  forall j, first <= j < finish os x -> cuts os md j = false.
Proof.
  intros code rc pc slow generic first setup last tail Built Unique X Code Free Here.
  assert (End : finish os x = last + length tail).
  { unfold finish. rewrite Code,!length_app. unfold slow,slow_lines. cbn [app length]. rewrite length_app.
    cbn [length]. unfold last,first,pc,setup,tail. lia. }
  rewrite Code in Here. destruct (placed_split _ _ _ _ Here) as [_ More].
  destruct (placed_split _ _ _ _ More) as [_ Slow]. destruct (placed_cons _ _ _ _ Slow) as [_ Label].
  destruct (placed_cons _ _ _ _ Label) as [At Body].
  replace (S (S (pc + length fast + length result))) with first in Body by (unfold first; lia).
  split; [unfold first; rewrite Nat.add_comm; cbn; now apply local_target|].
  change (placed_at code first (setup ++ SelectAdapterCall.generic_line :: tail)) in Body.
  destruct (placed_split _ _ _ _ Body) as [Setup Call]. destruct (placed_cons _ _ _ _ Call) as [Line After].
  split.
  { change (placed_at code first (setup ++ [SelectAdapterCall.generic_line] ++ tail)) in Body.
    rewrite app_assoc in Body. exact (proj1 (placed_split _ _ _ _ Body)). }
  split; [exact After|]. split.
  { apply nth_error_Some. unfold tail,return_lines in After. destruct (Abi.generic_result _) as [need out].
    destruct (placed_cons _ _ _ _ After) as [Test _]. unfold last. congruence. }
  split; [exact End|]. intros j Range. destruct (cuts os md j) eqn:Cut; [|reflexivity].
  apply existsb_exists in Cut as (y & Y & Cut). apply existsb_exists in Cut as (k & AtY & Eq).
  apply Nat.eqb_eq in Eq. subst k. assert (InY : start os y <= j <= finish os y).
  { destruct AtY as [<-|R]; [unfold finish; lia|pose proof (resume_bound os md _ _ R); lia]. }
  unfold first,pc in Range. destruct (file_apart os md x y Built X Y) as [<-|Apart]; [|lia].
  destruct AtY as [E|R]; [lia|]. unfold resumes in R. apply numbered_in in R as (i & l & Pick & Point).
  destruct (plan_call _ _ _) eqn:CallAt; [|contradiction]. destruct Point as [<-|[]].
  rewrite Code,!nth_error_app2 in Pick by lia. apply nth_error_In in Pick.
  rewrite forallb_forall in Free. specialize (Free _ Pick).
  rewrite (uninterrupted_line os md l (uninterrupted_outside os runtime_name l
    (fun n => runtime_external md os n Built) Free)) in CallAt.
  discriminate.
Qed.
