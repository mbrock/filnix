(** A function that makes no calls on its normal path can omit
    the frame link on entry. If a [[capability]] check fails, the
    runtime still needs the frame for the error report. The failure
    block links it while preserving both words of the bad pointer. *)

From Stdlib Require Import String ZArith List.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Layout Amd64Checks
  Amd64Flow Amd64Flight Amd64Reload Amd64Origin Amd64AllocatedOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** The unframed path reloads the thread into `%rsi` and uses
    `%rdx` to update the chain. A framed function has already
    linked its frame and needs no additional instructions. *)
Theorem rpanic_link_correct rt hs rc s thread origin :
  let cx := rc_cx rc in
  (rc_framed rc = false ->
    slots_laid_out cx /\ frame_encodable cx /\ frame_placed cx s /\
    origin_layout cx /\ thread_slot cx s thread /\
    call_origin rt cx origin /\ top_access cx s thread) ->
  exists t, run_flow rt hs (rpanic_link rc) s = Some (None,t,[]) /\
    get_reg S64 RAX t = get_reg S64 RAX s /\
    get_reg S64 RCX t = get_reg S64 RCX s /\
    (rc_framed rc = false -> linked_frame cx s t thread origin).
Proof.
  intros cx H. unfold rpanic_link. fold cx. destruct (rc_framed rc).
  - exists s. do 3 (split; [reflexivity|]). discriminate.
  - destruct (H eq_refl) as [L [E [F [Layout [[off [Slot Val]] [Origin Top]]]]]].
    set (u := set_reg S64 RSI thread s).
    assert (Load : run_flow rt hs (slot_load cx KThread "rsi") s = Some (None,u,[])).
    { apply checked_flow. unfold slot_load, with_slot. rewrite Slot. cbn [run_check].
      rewrite (load_pointer_word _ _ _ _ "rsi" RSI _ L E F Slot eq_refl), Val.
      reflexivity. }
    assert (Thread : get_reg S64 (thread_reg true) u = thread).
    { unfold u. rewrite get_set_reg_same by reflexivity.
      apply wrap_small. rewrite <- Val. apply read_at_range. }
    destruct (link_correct rt (advance hs (slot_load cx KThread "rsi")) cx u
                thread origin true E F Layout Origin Thread Top)
      as [t [Run [Linked Keep]]].
    exists t. split.
    + change (run_flow rt hs (slot_load cx KThread "rsi" ++ link_lines cx true) s =
                Some (None,t,[])).
      rewrite run_flow_app, Load, record_empty. exact Run.
    + split; [|split]; try (unfold get_reg; rewrite Keep by discriminate; reflexivity).
      intro. exact Linked.
Qed.
