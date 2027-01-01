(** A suspended caller knows its own conversion but not the child’s entry
    proof. We read the same return cell at the caller’s width, even when
    a different site supplied the framed execution. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Machine Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectContext SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require DirectManifest NextChoice GenericMiss JointInvariant JointReceipt StackWindow
  BufferedOrigin SelectReturn LinkedIR LinkedRows ConvertedDelivery ColdResume ColdLinked IndexedReport
  ExitHistory PrivateHeap Receipt MissEntry.
From Backend Require ColdActual ColdReceipt SharedExit BufferEntry PacketRoot RemoteCell ConvertedResult RemoteActual.
From Stdlib Require Import Bool.
Import ListNotations.
Section Image.
Context {extra : list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let links := NextChoice.links files (DirectManifest.owner providers).
Let E := ColdLinked.framed extra links.
Let entry loader := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let shared i D c := SharedExit.at_label_by (Gimso.ir_runs E) E (active_world V i D) (env (files i)) c.
Let actual := ColdActual.actual (extra:=extra) raw locate relocate V providers shared.
Lemma reread effect w ge c a b k v body m ys wa wb :
  indirect_call_conv (call_function c) (site_result a) (site_args a) (call_arguments c) = Some (Converted ys wa) ->
  BufferEntry.check (call_function c) b = true ->
  indirect_call_conv (call_function c) (site_result b) (site_args b) (call_arguments c) = Some (Converted ys wb) ->
  In (fn_ret (call_function c)) [RVoid;RClass W;RClass L;RClass P] ->
  ConvertedDelivery.returned effect w ge a c (Returned k) v body m ->
  ConvertedDelivery.returned effect w ge b c (Returned k) v body m.
Proof.
  intros First Test Second Kind
    [Ledger (o & zs & words & fr & fuel & ir & H & flags & arr & Conv & _ & Frame & Neg & Run & Parents & Final &
      Exit & Clean & Free & Restore & Links & Cell & Heap & Lock & Map & Limit & Slots & Held & Fit & _)].
  rewrite First in Conv. injection Conv as <- <-. apply andb_true_iff in Test as [_ Caller].
  destruct (RemoteCell.read _ _ _ _ _ _ _ _ _ _ Cell Caller) as (out & New & Typed).
  split; [exact Ledger|]. exists out,ys,wb,fr,fuel,ir,H,flags,arr. split; [exact Second|]. split.
  - rewrite (ConvertedResult.conv_words_spec _ _ _ _ _ _ Second).
    refine (ConvertedResult.cell_delivers _ _ _ _ _ _ _ _ _ Kind _ New).
    destruct (Abi.result_ret _) as [j| | |] eqn:T in Caller |- *; try destruct j; try discriminate; cbn; auto 6.
  - do 18 (split; [assumption|]). exact Typed.
Qed.

Theorem paid {loader} i p u j q D c how d a site cfg F xs ys words receive t :
  let child := BufferedOrigin.with_arguments a (if variadic_func (call_function a) then xs else ys) in
  LinkedRows.environments links -> entry loader i D c how ->
  GenericMiss.generic_entry_roots files locate relocate V links extra i p u j q D c how d a site cfg F ->
  call_arguments a = xs ->
  indirect_call_conv (call_function a) (site_result site) (site_args site) xs = Some (Converted ys words) ->
  actual (Suspend i (S p) D c receive) how j j d child (BufferedOrigin.packet ys xs) t ->
  StackWindow.full (BufferedOrigin.lender first) t ->
  exists o z, Receipt.receipt E (active_world V i D) (env (files i)) (env (files j)) F d a
    (address_of (addr (files i)) (S p)) t site o z.
Proof.
  intros child Envs Entry Ask Args Conv Report Full. specialize (Report eq_refl).
  pose proof Ask as (_ & _ & _ & _ & _ & args & f & label & tag & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & Check & Label & _ & Raw & Cont & _ & [Prov _] & [Ret _] & _).
  subst xs. subst a. cbn [call_function call_arguments] in Conv,child.
  unfold child in Report. destruct (variadic_func f) eqn:Var.
  - assert (Adapter : PacketRoot.adapter (mkFunctionCall label f args (c_mem cfg)
      (push_address u (address_of (addr (files i)) (S p)))) = true).
    { unfold PacketRoot.adapter. unfold BufferEntry.label,Abi.public_object in Label. cbv zeta in Label |- *.
      destruct (Abi.adapter_return (fn_ret f)); [|discriminate]. cbn in Label. rewrite Var in Label.
      injection Label as Lbl. cbn [call_function call_label]. now rewrite Var,<- Lbl,String.eqb_refl. }
    unfold BufferedOrigin.with_arguments in Report. cbn [call_label call_function call_memory call_machine] in Report.
    rewrite Adapter in Report. destruct Report as [[other Here] All].
    destruct (All other Here) as (body & z & Out). unfold ColdActual.at_label in Out. rewrite Adapter in Out.
    destruct Here as (ii & pp & uu & qq & DD & parent & recv & cf & FF & zs & wa & pl & rc & _ & Eq & _ & _ & _ &
      (_ & (_ & _ & First & _) & _ & _ & Kind & _) & _). injection Eq as <-.
    pose proof (reread _ _ _ _ other site _ _ _ _ _ _ _ First Check Conv Kind Out) as Read.
    destruct (ColdReceipt.offer_with (extra:=extra) raw locate units relocate V providers start first
      i p u j q D c how d _ site cfg F t body z Envs Entry Ask Read Full) as (_ & o & _ & Paid).
    now exists o,z.
  - assert (Off : PacketRoot.adapter (BufferedOrigin.with_arguments
      (mkFunctionCall label f args (c_mem cfg) (push_address u (address_of (addr (files i)) (S p)))) ys) = false).
    { unfold PacketRoot.adapter. cbn [BufferedOrigin.with_arguments call_function]. now rewrite Var. }
    rewrite Off in Report. destruct Report as (body & pre & Out).
    unfold shared,SharedExit.at_label_by,BufferedOrigin.fixed_buffer in Out. rewrite Off in Out.
    unfold BufferEntry.buffer in Out. cbn [BufferedOrigin.with_arguments call_function call_label] in Out.
    rewrite Label,String.eqb_refl in Out. cbn [andb negb] in Out.
    cbn [BufferedOrigin.with_arguments call_machine] in Out,Ret. rewrite Ret,Cont in Out.
    destruct (SharedExit.post _ _ _ _ _ _ _ _ Out) as (z & Result & Ledger).
    destruct (SharedExit.compiled _ _ _ _ _ _ _ _ site args words Result Var Check Conv) as (o & R).
    destruct Entry as (_ & _ & _ & _ & _ & _ & _ & Space & Within & _).
    destruct (JointReceipt.lender _ _ _ _ _ _ Prov Space) as (_ & Loan & _).
    exists o,z. exact (proj1 (ColdResume.leave (extra:=extra) files locate relocate V links i p u j q D c how d _ site cfg F t o z (c_mem cfg)
      Ask Envs Loan (Within t Full) (ExitHistory.begin _ _ _) Ledger (IndexedReport.forget _ _ _ _ _ _ _ _ _ _ R))).
Qed.
End Image.
