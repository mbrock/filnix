(** A generic entry reads only the prefix its parameters require.
    The caller can pass a wider integer or a double in the same cell.
    We check the values after conversion and keep the original packet
    for the variadic [[snapshot]]. *)
From Stdlib Require Import List ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Procedure SelectTerms SelectRep
  SelectRuntime SelectContext SelectImport SelectIndirectLink SelectGenericRead BufferEntry.
From Backend Require SelectGenericLocal SelectGenericStep SelectFlow PacketFacts LocatedTyped.
Import ListNotations.
Local Open Scope Z_scope.

Lemma canonical R ps ys zs : adapted R ps ys zs -> Forall (fun z => 0 <= z < 2^64) zs ->
  Forall2 (fun k x => LocatedTyped.canonical k x /\ match x with WLimit _ _ => False | _ => True end)
    (map fst ps) (firstn (length ps) ys).
Proof.
  induction 1 as [|n k ps ys zs z Kind Rest IH|n ps ys zs z lw cap Low Rest IH]; intros Bounds.
  - constructor.
  - inversion Bounds; subst. constructor; [|now apply IH].
    destruct Kind as [<-|[<-|[<-|[]]]]; split; try exact I; try assumption. apply wrap_range.
  - apply Forall_inv_tail,Forall_inv_tail in Bounds. constructor; [now split|now apply IH].
Qed.

(** A double occupies the same space as a long in the buffer. We
    recover the caller's original classes before asking the IR which
    conversions the callee must perform. *)
Theorem bind F w c site : let f := call_function c in let args := site_args site in
  check f site = true -> (length (fn_params f) <= length args)%nat ->
  entered_generic F w c (buffer_args args) -> exists ys words, cells w c (kept F) (readonly F) site ys words.
Proof.
  intros f args Test Enough (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Size & Count & Packet).
  unfold buffer_args in Count,Size. rewrite length_map in Count,Size.
  pose proof Test as Kinds. unfold check in Kinds. repeat rewrite andb_true_iff in Kinds.
  destruct Kinds as [[[[Len _] Params] Ret] _].
  assert (Types : Forall (fun p => In (fst p) [W;L;P;Double]) (fn_params f)).
  { apply Forall_forall. intros [k n] InP. apply forallb_forall with (x:=k) in Params.
    - destruct k; cbn in *; intuition discriminate.
    - apply in_map_iff. now exists (k,n). }
  assert (Result : In (fn_ret f) [RVoid;RClass W;RClass L;RClass P;RClass Double]).
  { destruct (fn_ret f) as [|k| |]; try destruct k; cbn in Ret |- *; intuition discriminate. }
  destruct (SelectGenericRead.conversion c _ _ _ (proj2 (SelectFlow.null_home _ _ _ _ _ 0) eq_refl)
    Types 0 (buffer_args args) _ ltac:(lia) ltac:(lia) ltac:(unfold buffer_args; now rewrite length_map) Packet)
    as (ys & zs & Conv & Given & Reads).
  rewrite SelectGenericLocal.saved_conversion in Conv.
  pose proof (SelectGenericStep.conversion f (site_result site) args _ _ Enough Result Conv) as Rule.
  eexists ys,_. split; [exact Test|]. split; [exact Enough|]. split; [exact Rule|].
  split; [exact Count|]. split; [exact Packet|]. split; [exact (proj1 (PacketFacts.described _ _ _ _ _ _ Packet))|].
  apply (canonical _ _ _ _ Given). clear -Reads. induction Reads; constructor; [|assumption].
  destruct H as (i & shadow & _ & _ & _ & <-). apply read_at_range.
Qed.
