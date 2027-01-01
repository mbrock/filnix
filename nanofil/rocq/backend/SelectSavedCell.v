(** A buffered function needs its destination even when all of its
    temporaries fit in registers. The allocator keeps that word through
    register assignment, root placement and alias installation. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Plan PlanTerm Fuse Abi Layout Regs Amd64StaticUsesLines Amd64Survives
  Amd64Machine Amd64Word Amd64Memory SelectRep SelectSavedBuffer.
From Backend Require Amd64SetjmpLayout.
Import ListNotations.
Local Open Scope Z_scope.

Lemma allocated sy f p rc n : lower_function sy f = Some p ->
  allocated_context sy f p = Some rc -> pl_return p = Buffer n ->
  exists d, slot (rc_cx rc) KRetbuf = Some d.
Proof.
  intros Low Chosen Large.
  assert (Plain : In KRetbuf (fr_plain (pl_frame (entry_plan f p)))).
  { assert (Eq : fr_plain (pl_frame (entry_plan f p)) = fr_plain (pl_frame p)).
    { unfold entry_plan,share_param_lowers. now destruct (shared_flights f). }
    rewrite Eq. unfold lower_function in Low. destruct (fused_blocks _ _); [|discriminate].
    destruct (signature _ _); [|discriminate]. destruct (return_protocol _) as [ret|]; [|discriminate].
    destruct (frame_of _ _ _ _) as [[[fr payload] count]|] eqn:Frame in Low; [|discriminate].
    destruct (all_some _ _) in Low; [|discriminate]. destruct (public_object _) in Low; [|discriminate].
    injection Low as <-. cbn [pl_return] in Large. subst ret. unfold frame_of in Frame.
    destruct (temp_storage _ _ _ _) as [[[keys lowers] als]|]; [|discriminate]. injection Frame as <- _ _.
    cbn [pl_frame fr_plain]. rewrite !in_app_iff. cbn [In]. tauto. }
  unfold allocated_context in Chosen. destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection Chosen as <-.
  assert (Here : forall regs, In KRetbuf (rplain_keys regs (pl_frame (entry_plan f p)))).
  { intro regs. apply filter_In. now split. }
  unfold slot. cbn [rc_cx]. unfold build_rctx.
  destruct (fold_left plain_slot _ _) as [[slots locals] off] eqn:Placed.
  pose proof (Amd64SetjmpLayout.plain_places _ (nm_empty,nm_empty,0) _
    (Here (build_name_reg_map (rev' names) O rm nm_empty)) ltac:(intros; discriminate)) as Has.
  rewrite Placed in Has. cbn [fst] in Has.
  destruct (place_callee_saves _ _ _) as [saves size].
  destruct (fold_left (lower_slot _) _ _) as [out i] eqn:Roots.
  match type of Roots with fold_left (lower_slot ?base) ?ks ?st = _ =>
    pose proof (Amd64SetjmpLayout.roots_keep base ks st _ Has) as Kept end.
  rewrite Roots in Kept. cbn [fst] in Kept.
  assert (Keep : forall als m, nm_find (key_term KRetbuf) m <> None ->
      nm_find (key_term KRetbuf) (add_alias_slots als out m) <> None).
  { induction als as [|[a b] als IH]; intros m H; [exact H|]. cbn [add_alias_slots]. apply IH.
    destruct (nm_find (key_term b) out) eqn:B; [|exact H]. rewrite nm_find_add. destruct (name_eqb _ _); congruence. }
  specialize (Keep (fr_aliases (pl_frame (entry_plan f p))) out Kept).
  cbn [rc_cx cx_slots]. destruct (nm_find _ (add_alias_slots _ _ _)); [eauto|contradiction].
Qed.
