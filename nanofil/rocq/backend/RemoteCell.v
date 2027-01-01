(** A variadic adapter writes one return cell. Two callers can agree on
    both halves of the [[snapshot]] and read that cell at different
    widths. We keep the execution, the raw outcome and the heap fixed. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Procedure Amd64File
  SelectTerms SelectRep SelectRuntime SelectIndirectLink SelectCrossEdge FunctionImage ImageViews.
From Backend Require ConvertedResult ConvertedDelivery BufferEntry OpenIR SelectAdapterStep MissEntry
  DirectManifest NextChoice LinkedIR RemoteActual BufferedOrigin SelectReturn.
Import ListNotations.

(** The payload describes the raw result independently of the reader. *)
Lemma read w K m ro c v raw a o r :
  buffer_result w K m ro c v a raw o -> BufferEntry.result_ok (Abi.result_ret r) = true ->
  exists out, buffer_result w K m ro c v r raw out /\ exists zs, OpenIR.result_packet r out zs.
Proof.
  intros (Flag & Len & x & lw & cp & [Data Aux] & Root & Shape & _) Test.
  destruct r as [|id k|]; try discriminate.
  - exists RetVoid. split; [split; [exact Flag|split; [exact Len|exists x,lw,cp; exact (conj (conj Data Aux) (conj Root (conj Shape eq_refl)))]]|now exists []].
  - exists (Ret (SelectAdapterStep.receive k x cp)). split.
    + split; [exact Flag|split; [exact Len|exists x,lw,cp; exact (conj (conj Data Aux) (conj Root (conj Shape eq_refl)))]].
    + eexists. split; [reflexivity|]. destruct k; try discriminate; split;
        try exact (wrap_range S32 x); try exact (wrap_range S64 x); try easy.
      split; [rewrite <- Data; apply read_at_range|easy].
Qed.

(** Both observations start from the same packet frame. A different
    converted prefix would invalidate the first step of the replay. *)
Lemma reread E w ge c a b k v raw m ys wa wb md K ro rc :
  indirect_call_conv (call_function c) (site_result a) (site_args a) (call_arguments c) = Some (Converted ys wa) ->
  MissEntry.entry w md c K ro b ys wb rc ->
  ConvertedDelivery.returned E w ge a c (Returned k) v raw m ->
  ConvertedDelivery.returned E w ge b c (Returned k) v raw m.
Proof.
  intros First (_ & (Test & _ & Second & _) & _ & _ & Kind & _)
    [Ledger (o & zs & words & fr & fuel & ir & H & flags & arr & Conv & _ & Frame & Neg & Run & Parents & Final &
      Exit & Clean & Free & Restore & Links & Cell & Heap & Lock & Map & Limit & Slots & Held & Fit & _)].
  rewrite First in Conv. injection Conv as <- <-. apply andb_true_iff in Test as [_ Caller].
  destruct (read _ _ _ _ _ _ _ _ _ _ Cell Caller) as (out & New & Typed).
  split; [exact Ledger|]. exists out,ys,wb,fr,fuel,ir,H,flags,arr. split; [exact Second|]. split.
  - rewrite (ConvertedResult.conv_words_spec _ _ _ _ _ _ Second).
    refine (ConvertedResult.cell_delivers _ _ _ _ _ _ _ _ _ Kind _ New).
    destruct (Abi.result_ret _) as [j| | |] eqn:T in Caller |- *; try destruct j; try discriminate; cbn; auto 6.
  - do 18 (split; [assumption|]). exact Typed.
Qed.

Lemma returning E w ge site c k v raw m : ConvertedDelivery.returned E w ge site c (Returned k) v raw m ->
  k = SelectReturn.caller_pc (call_machine c).
Proof.
  intros [_ (o & ys & words & fr & fuel & ir & H & flags & arr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [Pc _] & _)].
  exact Pc.
Qed.

(** The two origins share the child binding and suspended frame. The
    second origin must independently justify its instruction and entry. *)
Theorem all_sites {count} extra (raw : Fin.t count -> file) locate relocate V providers frame prev j d c how a b k v o m :
  let files := NextChoice.image raw (DirectManifest.owner providers) V in
  let E := LinkedIR.E_link_roots extra (NextChoice.links files (DirectManifest.owner providers)) in
  let answer site := ConvertedDelivery.returned E (active_world V j d) (env (files j)) site c (Returned k) v o m in
  let origin := RemoteActual.origin (extra:=extra) raw locate relocate V providers frame prev j d c how in
  origin a -> origin b -> answer a -> answer b.
Proof.
  intros files E answer origin
    (i & p & u & q & D & parent & recv & cfg & F & ys & wa & pl & rc & _ & -> & _ & _ & _ & (_ & (_ & _ & First & _) & _) & _)
    (i' & p' & u' & q' & D' & parent' & recv' & cfg' & F' & zs & wb & pl' & rc' & _ & Eq & _ & _ & _ & Ready & _) Report.
  injection Eq as <-. eapply reread; [exact First|exact Ready|exact Report].
Qed.
