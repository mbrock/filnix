(** A local adapter that receives too few words calls the argument
    size reporter. The machine must stop there, before the adapter
    reads any missing word. The IR stops at the checked call. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditDecodeProof Amd64File Located Gimso SelectRep SelectFile SelectFragment SelectMoves
  SelectCompare SelectPanic SelectGenericEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma short_call ge lo f st locals b rest j cs m fuel res q n base args g xs :
  let e := view (lo_place lo f) st in
  lookup q e = Some (WPtr (mkPtr base (Fn n))) -> function_check_res ge (mkPtr base (Fn n)) = Some ok ->
  map_option (arg_x ge e) args = Some xs -> find_fn ge n = Some (Semantics.Defined g) ->
  (List.length args < List.length (fn_params g))%nat ->
  lfinal ge lo (cursor f st locals cs b (RawCall res (Tmp q) args :: rest) j m fuel) (Semantics.Trap ArgumentSize).
Proof.
  intros e Q Checked Args Find Short. subst e. exists st. split; [apply loses_same|].
  unfold final,Semantics.step. cbn -[view lookup map_option find_fn function_check_res indirect_call_conv]. rewrite Q.
  cbn -[view map_option find_fn function_check_res indirect_call_conv]. rewrite Args,Checked.
  cbn -[find_fn indirect_call_conv]. rewrite Find. unfold indirect_call_conv. cbv zeta.
  rewrite length_map,(proj2 (Nat.ltb_lt _ _) Short). reflexivity.
Qed.

Lemma report_short {functions : FileCall.table} {rt code} (a : addresses rt code) c ge lo l u pc short need :
  let s := call_machine c in 0 <= need <= 256 -> 8 <= stack u <= stack s ->
  limit s - stack_slack <= stack u - 8 -> label_pc code "filc_cc_args_check_failure" = None ->
  lfinal ge lo l (Semantics.Trap ArgumentSize) ->
  fragment (FileCall.result functions) a c ge lo (fun _ _ _ => False) (tl (short_args short need)) pc l u.
Proof.
  intros s Range Bound Floor External Final.
  set (t := set_reg S64 RDI (get_reg S64 RDX u) u).
  set (v := set_reg S32 RSI (wrap S32 need) t).
  assert (Fits : immediate_fits S32 need = true).
  { unfold immediate_fits. apply Bool.andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; cbn; lia. }
  cbn [short_args tl].
  eapply before_report with (v:=t); [eapply decoded_move; [auto|reflexivity|intros; discriminate|reflexivity]|].
  eapply before_report with (v:=v).
  { eapply decoded_move with (i:=IMov S32 (SImm need) RSI); [auto| |intros; discriminate|reflexivity].
    lazy -[immediate_fits]. now rewrite Fits. }
  split; [eexists; split; [reflexivity|intros; discriminate]|]. intro h.
  exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  assert (D : file_decode code (ins0 "call" [plt "filc_cc_args_check_failure"]) = Some (Extra (Report (Semantics.Trap ArgumentSize)))).
  { unfold file_decode. cbn [local_call helper_form ins0 plt]. now rewrite External. }
  split.
  - eexists. split; [exact D|]. intros addr n access Touch.
    change (Some (wrap S64 (stack u - 8),8,Syntax.Write) = Some (addr,n,access)) in Touch.
    rewrite wrap_small in Touch by (pose proof (get_reg_range S64 RSP u); unfold stack in *; lia).
    injection Touch as <- <- <-. left. left. fold s. intuition lia.
  - intro last. rewrite (reporter_stop a last _ _ _ _ D). exists l. split; [apply rt_refl|exact Final].
Qed.
