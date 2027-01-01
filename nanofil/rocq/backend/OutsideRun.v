(** The machine calls a library adapter through the second word of the function object. Its checked row
    explains which library step can answer the call. *)

From Stdlib Require Import List String ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Memory.
From Backend Require Import SelectTerms Layout Amd64Word Amd64Machine Amd64Step Amd64Flow Amd64File Located
  SelectRep SelectFile SelectRuntime SelectIndirectLink OpenIR SelectCrossEdge FunctionImage OutsideRow
  SelectDriver SelectRouting.
From Backend Require Provider LibraryPacket ImagePolicy SelectRun.
Import ListNotations.
Local Open Scope Z_scope.
Section Run.
Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (i : Fin.t count) (w : world) (abort : string -> machine -> Provider.refusal -> Prop).
Let A := files i.
Let a := addr A.
Let ge := env A.
Let lo := layout_of (program A).
Context (route:routing a) (relocate:Fin.t count -> string -> option Z)
  (owned : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop)
  (result : FileCall.exit_contract) (E:OpenIR.effect) (cut:nat -> bool)
  (inv:function_call -> lconfig -> nat -> machine -> Prop) (c:function_call) (l:lconfig).
Let run := run_by route (OutsideStep:=E) owned result ge lo cut inv c.
Theorem step eff n base g generic key sig d args p u (accept:machine -> Prop) :
  row eff files locate i w abort n base g generic key Adapter sig d args ->
  get_reg S64 RSI u = base -> represents_memory w u (lc_mem l) ->
  nth_error (code A) p = Some generic_line ->
  (forall x v, SelectRun.leaves (policy_of route) x v = ImagePolicy.leaves files locate relocate i x v) ->
  8 <= stack u -> owned c (lc_mem l) u (stack u-8) 8 Write ->
  (match call_helper (rt A) key u with Some v => accept v | None =>
    exists why, helper_stop (rt A) key u = Some why /\ finished result ge lo c l (RuntimeStop key why) u end) ->
  (forall v, call_helper (rt A) key u = Some v -> accept v -> run (cut (S p)) l (S p) v) -> run false l p u.
Proof.
  intros (_ & _ & _ & _ & Object & Max & _ & Away & (Local & Ext & Reporter & Ne) & _ & _ & Header)
    Base Mem Line Policy Low Stack Answer Resume.
  assert (Addr : effective_address (mkAddress RSI 8) u = base+8).
  { unfold effective_address. cbn [address_base address_displacement]. rewrite Base. apply wrap_small.
    pose proof (get_reg_range S64 RSI u). lia. }
  assert (Push : wrap S64 (stack u-8) = stack u-8).
  { apply wrap_small. pose proof (get_reg_range S64 RSP u). unfold stack in *. lia. }
  assert (Target : accessible S64 (base+8) u = true /\ word_at u (base+8) = generic).
  { destruct (fast_object w n) as [[actual entry]|].
    - destruct Header as (_ & _ & _ & _ & _ & Words). destruct (Words u _ Mem) as (_ & _ & M & H & _). auto.
    - destruct Header as (_ & (_ & Words) & _). exact (proj2 (proj2 (Words u _ Mem))). }
  destruct Target as [Map Word]. unfold FunctionImage.lookup in Away. rewrite Local in Away.
  assert (Decode : file_decode (code A) generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
  eapply routed_line; [exact Line| | |].
  - unfold stays. rewrite Policy. eapply LibraryPacket.here; [now rewrite Addr,Word|exact Away].
  - eexists. split; [exact Decode|]. intros x z r [Read|[_ Write]].
    + injection Read as <- <- <-. right. left. right. right. right. split; [reflexivity|]. split; [reflexivity|].
      exists n,(base-16). split; [exact Object|]. cbn [access_address]. rewrite Addr. intuition lia.
    + change (Some (wrap S64 (stack u-8),8,Syntax.Write) = Some (x,z,r)) in Write.
      rewrite Push in Write. injection Write as <- <- <-. left. exact Stack.
  - intro h. unfold word_at in Word. pose proof (indirect_external a h p _ _ u key Decode ltac:(now rewrite Addr)
      ltac:(now rewrite Addr,Word) ltac:(now rewrite Addr,Word)) as Step. unfold generic_line,ins in Step.
    rewrite Step,Reporter. apply String.eqb_neq in Ne. rewrite Ne.
    unfold helper_result. destruct (call_helper (rt A) key u) as [v|] eqn:H.
    + exists l. split; [apply rt_refl|]. now apply Resume.
    + destruct Answer as (why & Stop & Done). unfold without_return, runtime_stop. now rewrite Stop.
Qed.
End Run.
