(** One machine step can admit several explanations. We activate only
    the fixed packet in this explanation. Its caller still receives the
    ordinary result, even if a nested call uses a variadic adapter. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require DirectManifest NextChoice BufferedOrigin NativeEntry LinkedRows SelectReturn
  FixedActivation JointInvariant Push PushPlan GenericMiss SharedExit IndexedReport ConvertedLeave
  ExitHistory JointReceipt RemoteConsumer SelectIndirectLink.
Import ListNotations.
Local Open Scope Z_scope.
Section Image.
Context {extra : list Values.ptr}.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let called := NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first.
Variable ptr : JointInvariant.test count.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let cur j d child := JointInvariant.cur_by (extra:=extra) ptr raw locate units relocate V providers start first Linked Services
  (RemoteConsumer.portable (extra:=extra) raw V providers) (SharedExit.at_label (extra:=extra) raw V providers j d child) j d child.
Hypothesis Envs : LinkedRows.environments L.
Lemma fixed log i p u j q v rest D c how d child bound receive :
  let stack := (Suspend i (S p) D c receive,how)::rest in
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  explains_extended_roots (extra:=extra) files locate units relocate V L start first log rest i i D c how -> entry i D c how ->
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound -> BufferedOrigin.fixed_buffer child = true ->
  (called j d child bound -> entry j d child bound) ->
  (entry j d child bound -> label_pc (code (files j)) (call_label child) = Some q -> cur j d child bound q (call_machine child)) ->
  PushPlan.body_point raw locate relocate V providers first stack j child bound q v /\
  entry j d child bound /\ JointInvariant.finish (extra:=extra) raw locate V providers first stack j d child bound /\
  cur j d child bound q v.
Proof.
  cbv zeta. intros (Run & _ & _ & op & suf & args & h & At & Step) Parent Entry Event Account On Activate Select.
  destruct (GenericMiss.grounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Event) as (Machine & Pc & _).
  assert (Reached : explains_extended_roots (extra:=extra) files locate units relocate V L start first (into i p u j q::log)
    ((Suspend i (S p) D c receive,how)::rest) j j d child bound) by (eapply missed_call; eassumption).
  pose proof (threaded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reached) as [Tie _].
  destruct Event as (a & s & cfg & F & ys & words & fr & Ask & Conv & Eq & Bound & Frame & Reply).
  pose proof Ask as (Line & _ & Route & _ & [Here _] & xs & f & label & tag & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & Check & _ & _ & Raw & Cont & _ & [Prov _] & [Ret _] & _).
  pose proof (execute files locate relocate start first log i p u _ _ _ h j q (Some (into i p u j q)) _ Run At Step) as Go.
  rewrite Line in At. injection At as <- <- <-.
  change (step files locate relocate i p h SelectIndirectLink.generic_line u = Some (next j q (Some (into i p u j q)),v)) in Step.
  assert (Eqv : v = call_machine child).
  { rewrite Machine. unfold step in Step. rewrite Route in Step. unfold enter_local in Step. destruct (_ && _)%bool; [|discriminate]. now injection Step. }
  subst v.
  assert (Child : entry j d child bound).
  { apply Activate. exists (into i p u j q::log),((Suspend i (S p) D c receive,how)::rest),q. auto. }
  assert (K : SelectReturn.caller_pc (call_machine child) = address_of (addr (files i)) (S p)).
  { rewrite Eq. exact (eq_trans Ret Cont). }
  split.
  - split; [exact Tie|]. split; [exact K|]. exists []. split; [apply begin_at; exact Pc|constructor].
  - split; [exact Child|]. split; [|exact (Select Child Pc)].
    intros y Actual. rewrite K,Here. intro Full. do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [|intro;exact Actual].
    destruct Entry as (_ & _ & _ & _ & _ & _ & _ & Space & Within & _).
    destruct Actual as (o & pre & Exit). unfold SharedExit.at_label in Exit. cbn zeta in Exit. rewrite On,K in Exit.
    destruct (SharedExit.post _ _ _ _ _ _ _ _ Exit) as (t & Result & Ledger).
    destruct Child as (_ & _ & Act & _).
    destruct (FixedActivation.activation _ _ _ _ Act On) as (_ & _ & z & zs & (_ & Fixed & _) & _).
    subst child. change (variadic_func (call_function a) = false) in Fixed.
    rewrite Fixed in Result,Ledger. rewrite Reply. subst a.
    destruct (SharedExit.compiled _ _ _ _ _ _ _ _ s xs words Result Fixed Check Conv) as (delivered & Report).
    destruct (JointReceipt.lender _ _ _ _ _ _ Prov Space) as (_ & Loan & _).
    exists delivered,t. exact (proj1 (ConvertedLeave.leave (extra:=extra) files locate relocate V L i p u j q D c how d _ s cfg F y delivered t (c_mem cfg)
      Ask Envs Loan (Within y Full) (ExitHistory.begin _ _ _) Ledger (IndexedReport.forget _ _ _ _ _ _ _ _ _ _ Report))).
Qed.
End Image.
