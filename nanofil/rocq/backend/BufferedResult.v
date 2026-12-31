(** The private body returns in registers. The [[fast-generic-convention|adapter]] puts those
    words in the caller's buffer before it restores the saved registers. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64AllocatedHome
  Amd64File Located Gimso SelectRep SelectTerms SelectFile SelectReturn SelectRuntime
  SelectRelease SelectAdapterExit SelectAdapterResume SelectIndirectLink SelectGenericSend.
From Backend Require SelectFramed SelectFileExit SelectAdapterStep LocatedTyped.
Import ListNotations.
Local Open Scope Z_scope.

Section Return.
Variable c : function_call.
Let s := call_machine c.
Let r := fn_ret (call_function c).
Variable v : machine.
Variable drop : Z.
Variable g h : havoc.
Let t := restored c r (released drop g v) s false h.

Lemma registers : 0 <= drop -> stack v + drop = stack s - 8 ->
  (forall x, In x [RBP; R12; R13; R14; R15] -> get_reg S64 x v = get_reg S64 x s) ->
  top_link s v = top_link s s -> SelectFramed.restored c (caller_pc s) t.
Proof.
  intros Low Pos Keep Link. split; [reflexivity|]. split.
  - unfold t,restored,stack at 1. rewrite get_set_reg_same by easy.
    change (wrap S64 (stack (released drop g v) + 0 + 16) = wrap S64 (stack s + 8)).
    pose proof (get_reg_range S64 RSP s) as High. fold (stack s) in High.
    pose proof (get_reg_range S64 RSP v) as Min. fold (stack v) in Min.
    rewrite released_stack, (wrap_small S64 (stack v + drop)) by lia. f_equal. lia.
  - split.
    + replace (get_reg S64 RBP t) with (get_reg S64 RBP (released drop g v)) by
        (unfold t,restored,staged; destruct (double_result r); reflexivity).
      rewrite released_reg by easy. apply Keep. now left.
    + split.
      * intros x InX. unfold t,restored,extra_restored,SelectThunkExit.pop.
        destruct InX as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [home_register];
          repeat rewrite get_set_reg_other by discriminate;
          try (rewrite get_set_reg_same by easy; apply wrap_small,get_reg_range).
        all: unfold staged; destruct (double_result r).
        all: match goal with |- get_reg _ ?x _ = _ => transitivity (get_reg S64 x (released drop g v)) end;
          [reflexivity|rewrite released_reg by (cbn;discriminate); apply Keep; cbn; auto 8].
      * change (top_link s t = top_link s s). rewrite <- Link. apply read_at_agree. intros i I. cbn in I. unfold t.
        rewrite restored_bytes; [now rewrite released_bytes|]. unfold cc,cc_at. fold s. lia.
Qed.

Lemma payload w K m pre ro o : In r [RVoid;RClass W;RClass L;RClass P; RClass Double] ->
  SelectFileExit.packet r o -> exit_registers K ro pre (Returned (caller_pc s)) (staged r v) o ->
  (forall p, o = Ret (WPtr p) -> home_lower w K m ro t (get_reg S64 RCX v) (ptr_cap p)) ->
  forall dst, r = Abi.result_ret dst -> buffer_result w K m ro c t dst o o.
Proof.
  intros Kind Packet Words Pin dst Eq. destruct (Packet dst Eq) as [ys Valid].
  assert (Zero : home_lower w K m ro t 0 CNone) by (left;left;split;[constructor|now left]).
  assert (Cell : cell_at s t 0 (result_half false (clear_half r false) (staged r v))
    (result_half true (clear_half r true) (staged r v))).
  { split; unfold t; rewrite restored_word; unfold result_half,staged; destruct (double_result r), (clear_half r _); try reflexivity;
      try (now rewrite released_reg by easy); unfold released; destruct (drop >? 0); reflexivity. }
  unfold buffer_result,buffer_payload,buffer_cell. fold r. fold s.
  assert (Flag : get_reg S64 RAX t = 0).
  { replace (get_reg S64 RAX t) with (get_reg S64 RAX (released drop g v)) by
      (unfold t,restored,staged; destruct (double_result r); reflexivity). rewrite released_reg by easy.
    assert (EqA : get_reg S64 RAX (staged r v) = get_reg S64 RAX v) by (unfold staged; destruct (double_result r); reflexivity). rewrite <- EqA. destruct o as [[| |]| | | | | | | |]; cbn in Words; intuition. }
  split; [exact Flag|]. split; [reflexivity|].
  rewrite Eq in Words,Cell,Kind |- *. destruct dst as [|n k|ds]; [| |cbn in Kind; intuition discriminate].
  - destruct o; try contradiction. exists 0,0,CNone. split; [exact Cell|]. split; [exact Zero|easy].
  - destruct o as [x| | | | | | | |]; try contradiction. destruct Valid as [_ [Canon _]].
    destruct k; cbn in Kind; try (intuition discriminate); destruct x as [z|p|]; try contradiction.
    + destruct Words as [_ Data]. exists z,0,CNone. rewrite <- Data in *.
      split; [exact Cell|]. split; [exact Zero|]. split; [easy|]. cbn [SelectAdapterStep.receive].
      now rewrite wrap_small by exact Canon.
    + destruct Words as [_ Data]. exists z,0,CNone. rewrite <- Data in *.
      split; [exact Cell|]. split; [exact Zero|]. split; [easy|]. cbn [SelectAdapterStep.receive].
      now rewrite wrap_small by exact Canon.
    + destruct Words as [_ [Data _]]. exists (get_reg S64 RDX v),(get_reg S64 RCX v),(ptr_cap p).
      split; [exact Cell|]. split; [now apply Pin|]. change (get_reg S64 RDX v = ptr_addr p) in Data. destruct p. now rewrite Data.

    + destruct Words as [_ Data]. exists z,0,CNone. rewrite <- Data in *.
      split; [exact Cell|]. split; [exact Zero|]. split; [easy|]. cbn [SelectAdapterStep.receive].
      now rewrite wrap_small by exact Canon.
Qed.
End Return.
