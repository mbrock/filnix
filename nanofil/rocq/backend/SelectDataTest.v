(** Each data return guard compares two values and branches on the
    result. A taken branch can skip the remaining header reads. Only
    the path that reaches the copy needs a runtime call contract. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64File Amd64Checks
  Located Gimso SelectRep SelectFile SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section Test.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt code}
  (a : addresses rt code) (mode : routing a) (ge : genv) (lo : layout) (cut : nat -> bool)
  (rep : function_call -> lconfig -> nat -> machine -> Prop) (c : function_call) (l : lconfig).
Let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut rep c.

Definition guards pc u lines := placed_at code pc lines ->
  (forall j, pc < j < pc + List.length lines -> cut j = false) ->
  reaches mode c pc u -> run false l pc u.

Lemma test_pair pc u op size args jump cc dst tail effect take :
  op <> "call" -> jump <> "call" ->
  permitted FileCall.owned a lo c l u (ins op size args) ->
  (forall h, file_step a h pc (ins op size args) u = Some (Go (S pc),set_flags h effect u)) ->
  file_decode code (ins0 jump [sym dst]) = Some (Basic (Jump (Some cc) dst)) ->
  (forall h v, file_step a h (S pc) (ins0 jump [sym dst]) v =
    option_map (fun j => (Go j,v)) (resume_pc code (S (S pc))
      (if condition_holds cc (flags v) then Some dst else None))) ->
  (forall h, condition_holds cc (flags (set_flags h effect u)) = take) ->
  tail <> [] ->
  (forall h, let v := set_flags h effect u in
    if take then exists j, label_pc code dst = Some j /\ run (cut j) l j v
    else guards (S (S pc)) v tail) ->
  guards pc u (ins op size args :: ins0 jump [sym dst] :: tail).
Proof.
  intros Local Next Safe Step Decode Branch Decide More End Here Inside Reach.
  destruct (placed_tail _ _ _ _ Here) as [At Rest]. destruct (placed_tail _ _ _ _ Rest) as [To Later].
  cbn [List.length] in Inside. eapply routed_line; [exact At|now apply ordinary_here|exact Safe|].
  intro h. rewrite Step. exists l. split; [apply rt_refl|]. rewrite Inside by lia.
  eapply routed_line; [exact To|now apply ordinary_here| |].
  - eexists. split; [exact Decode|]. intros p n r Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h'. rewrite Branch,Decide. specialize (End h). cbn zeta in End.
    assert (Prefix : reaches mode c (S pc) (set_flags h effect u)).
    { eapply reach_step; [exact Reach|exact At|now apply ordinary_here|apply Step]. }
    destruct take.
    + destruct End as (j & Jump & Run). unfold resume_pc. rewrite Jump. exists l. split; [apply rt_refl|exact Run].
    + exists l. split; [apply rt_refl|].
      assert (Len : 0 < List.length tail) by (destruct tail; [contradiction|cbn; lia]).
      rewrite Inside by lia. apply End; [exact Later|intros; apply Inside; lia|].
      eapply reach_step with (h:=h'); [exact Prefix|exact To|now apply ordinary_here|].
      rewrite Branch,Decide. reflexivity.
Qed.
End Test.
