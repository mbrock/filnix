(** The processor copies a result after the caller has already bound
    it. Both pointer and scalar copies preserve every fact about the
    caller's located cursor, including its paid prefix. *)
From Stdlib Require Import List Relations.
From Backend Require Import Amd64File Amd64AuditCompiler Located SelectTerms SelectRep SelectDriver SelectInv SelectRouting.
From Backend Require SelectRuntime.
Import ListNotations.

Theorem finish (P : function_call -> lconfig -> Prop) w md os {rt} (a : addresses rt (output_lines os)) ge
    (route : routing a) skip c l pc u E result :
  SelectRuntime.origin_links w rt -> ~ item_start os md pc -> P c l /\ inv_at_by w md os a ge true route skip c l pc u ->
  run_by route (OutsideStep:=E) FileCall.owned result ge (layout_of md) (cuts os md)
    (rep os md (fun d next j v => P d next /\ inv_by w md os a ge true route d next j v)) c false l pc u.
Proof.
  intros Origins Interior [History Inv].
  assert (Run : run_by route (OutsideStep:=E) FileCall.owned result ge (layout_of md) (cuts os md)
    (cursor_post w md os a ge true route l) c false l pc u).
  { pose proof Inv as [_ _ _ _ _ _ Phase _ _ _ _].
    destruct skip as [|d [|e ds]]; [|exact (finish_pointer_exact w md os a ge true route c l pc u d Origins Inv)|contradiction].
    change (phase w md os a c l pc u) in Phase.
    destruct Phase as [inner fr st cs fuel pc v Fr Load Seed Incoming (x & X & Eq & _)|l pc u Control Frame Start|
      l pc u rc d Resume [Frame (pop & Room & Window & Pending)] _|inner f first st cs fuel pc v Promotion].
    - exfalso. apply Interior. now exists x.
    - contradiction.
    - exact (finish_pending_exact w md os a ge true route c l pc u rc d pop Origins Inv Frame Room Window Pending).
    - destruct Promotion as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & x & im & X & _ & Eq & _).
      exfalso. apply Interior. now exists x. }
  eapply settle_by; [|exact Run].
  intros last j v _ [-> [Site State]]. exists l. split; [apply rt_refl|]. exact (conj Site (conj History State)).
Qed.
