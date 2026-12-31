(** A caller may request a different width from the one the callee
    wrote to the return cell. The packet-indexed handler will use the
    [[fast-generic-convention|adapter]] conversion below to interpret
    the stored bits. No top-level theorem uses it yet. *)
From Stdlib Require Import List ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine SelectTerms SelectRep SelectRuntime SelectIndirectLink.
From Backend Require Abi LinkedIR SelectGenericSend SelectAdapterStep.
Import ListNotations.
Local Open Scope Z_scope.
(** The caller and callee agree on whether to convert the return words
    before either side reads the result. *)
Definition conv_words f r := let cw := result_words r in
  let data := match fn_ret f with RData => true | _ => false end in
  let kw := if data then cw else return_words (fn_ret f) in
  if data || same_words cw kw then None else Some (cw, kw).

(** The signature determines the conversion independently of the argument values. *)
Lemma conv_words_spec f r args xs ys words :
  indirect_call_conv f r args xs = Some (Converted ys words) -> words = conv_words f r.
Proof.
  unfold indirect_call_conv, conv_words. cbv zeta. destruct (_ <? _)%nat; [discriminate|].
  destruct (map2_option _ _ _); [|discriminate]. cbn. intros [= _ <-]. reflexivity.
Qed.

(** Reading the cell gives the value that the linked IR delivers to the caller. *)
Lemma cell_delivers w K m ro c v r raw o :
  In (fn_ret (call_function c)) [RVoid; RClass W; RClass L; RClass P] ->
  In (Abi.result_ret r) [RVoid; RClass W; RClass L; RClass P; RClass Double] ->
  buffer_result w K m ro c v r raw o ->
  LinkedIR.delivery r (conv_words (call_function c) r) raw = Some o.
Proof.
  intros Callee Caller (_ & _ & x & lw & cap & [X _] & _ & Shape & Out).
  assert (Range : wrap S64 x = x) by (rewrite <- X; apply wrap_small, read_at_range).
  assert (Mod : x mod 2 ^ 64 = x) by exact Range.
  unfold conv_words.
  destruct (fn_ret (call_function c)) as [k| | |] eqn:Ret; try destruct k; cbn in Callee; try (exfalso; intuition discriminate).
  all: destruct raw as [[z|p|]| | | | | | | |]; try contradiction.
  all: destruct r as [|d j|rs]; cbn in Caller; try (exfalso; intuition discriminate); subst o.
  all: try destruct j; cbn in Caller; try (exfalso; intuition discriminate).
  all: try (destruct Shape as (-> & -> & ->)); try subst p.
  all: cbn; unfold SelectAdapterStep.receive; try rewrite Range; try rewrite Mod; try reflexivity.
  all: do 3 f_equal; exact Mod.
Qed.

From Backend Require BufferEntry OpenIR.

(** The caller can also discard a result that the provider wrote. *)
Lemma read w K m ro c v raw r :
  In (fn_ret (call_function c)) [RVoid; RClass W; RClass L; RClass P] ->
  BufferEntry.result_ok (Abi.result_ret r) = true ->
  (forall dst, fn_ret (call_function c) = Abi.result_ret dst -> buffer_result w K m ro c v dst raw raw) ->
  exists o, buffer_result w K m ro c v r raw o /\ exists zs, OpenIR.result_packet r o zs.
Proof.
  intros Kind Test Payload.
  assert (Own : exists dst, fn_ret (call_function c) = Abi.result_ret dst).
  { destruct Kind as [<-|[<-|[<-|[<-|[]]]]]; [exists CVoid|exists (CResult va_snapshot W)|
      exists (CResult va_snapshot L)|exists (CResult va_snapshot P)]; reflexivity. }
  destruct Own as [dst Eq]. destruct (Payload dst Eq) as (Flag & Len & x & lw & cp & [Data Aux] & Root & Shape & _).
  destruct r as [|id k|]; try discriminate.
  - exists RetVoid. split; [split; [exact Flag|split; [exact Len|exists x,lw,cp; exact (conj (conj Data Aux) (conj Root (conj Shape eq_refl)))]]|now exists []].
  - exists (Ret (SelectAdapterStep.receive k x cp)). split.
    + split; [exact Flag|split; [exact Len|exists x,lw,cp; exact (conj (conj Data Aux) (conj Root (conj Shape eq_refl)))]].
    + eexists. split; [reflexivity|]. destruct k; try discriminate; split;
        try exact (wrap_range S32 x); try exact (wrap_range S64 x); try easy.
      split; [rewrite <- Data; apply read_at_range|easy].
Qed.
