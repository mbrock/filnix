(** Two callers can send the same packet from different instructions.
    The suspended [[frame]] and both bindings determine which accounts
    the adapter must answer. Each account keeps its own call site. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectContext SelectImport SelectCrossEdge FunctionImage ImageViews.
From Backend Require DirectManifest NextChoice GenericMiss JointInvariant StackWindow BufferedOrigin
  SelectReturn LinkedIR LinkedRows ConvertedDelivery Receipt MissEntry SelectCrossMap PacketRoot
  RemoteReceipt RemoteActivation PushPlan SharedExit Spine BufferEntry Amd64StaticUsesLines.
Import ListNotations.

(** The instruction fixes the whole site, including the continuation.
    The temporary's value fixes the function name. *)
Lemma unique ge cfg a b : indirect_site ge cfg a -> indirect_site ge cfg b -> a = b.
Proof.
  destruct a,b. intros (_ & q & x & At & Value & _) (_ & r & y & Other & Read & _).
  cbn in At,Other,Value,Read. rewrite At in Other. injection Other as -> -> -> -> -> ->.
  rewrite Value in Read. injection Read as _ ->. reflexivity.
Qed.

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
Let L := NextChoice.links files (DirectManifest.owner providers).
Let E := LinkedIR.E_link_roots extra L.
Let entry loader := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let reason c := Returned (SelectReturn.caller_pc (call_machine c)).

(** The witness comes from the crossing. We do not try to recover a
    unique source instruction from the contents of the registers. *)
Definition origin frame prev j d child bound site :=
  exists i p u q D c receive cfg F ys words pl rc,
    frame = Suspend i (S p) D c receive /\
    bound = BufferedOrigin.packet ys (call_arguments child) /\
    GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c prev d child site cfg F /\
    Abi.lower_function (Abi.module_symbols (program (files j))) (call_function child) = Some pl /\
    Amd64StaticUsesLines.allocated_context (Abi.module_symbols (program (files j))) (call_function child) pl = Some rc /\
    MissEntry.entry (active_world V j d) (program (files j)) child
      (SelectCrossMap.live (active_world V j d) (kept F) (call_machine child) (call_memory child))
      (readonly F) site ys words rc /\
    receive = (fun y => exists o m, Receipt.receipt E (active_world V i D) (env (files i))
      (env (files j)) F d child (address_of (addr (files i)) (S p)) y site o m).

Variable fallback : id -> footprint -> function_call -> FileCall.exit_contract.
Definition at_label j d child bound site : FileCall.exit_contract :=
  match bound with
  | BufferedOrigin.ordinary => fallback j d child
  | BufferedOrigin.packet _ _ => if PacketRoot.adapter child
      then ConvertedDelivery.returned E (active_world V j d) (env (files j)) site
      else fallback j d child
  end.
Definition actual frame prev (j caller:id) d child bound v := caller = j ->
  match bound with
  | BufferedOrigin.ordinary => exists o m, fallback j d child child (reason child) v o m
  | BufferedOrigin.packet _ _ => if PacketRoot.adapter child then
      (exists site, origin frame prev j d child bound site) /\
      forall site, origin frame prev j d child bound site ->
        exists o m, at_label j d child bound site child (reason child) v o m
    else exists o m, fallback j d child child (reason child) v o m
  end.

(** A second site cannot replace the one at this configuration, even
    if both instructions have the same argument and result classes. *)
Lemma unrelated i p u j q D c prev d child site cfg F other :
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c prev d child site cfg F ->
  other <> site -> ~ indirect_site (env (files i)) cfg other.
Proof.
  intros (_ & _ & _ & _ & _ & xs & f & sym & tag & thread & _ & Here & _) Ne There.
  exact (Ne (unique _ _ _ _ There Here)).
Qed.

(** The saved packet cannot stand for a different snapshot. *)
Lemma snapshot frame prev j d child ys xs site :
  origin frame prev j d child (BufferedOrigin.packet ys xs) site -> xs = call_arguments child.
Proof.
  intros (i & p & u & q & D & c & receive & cfg & F & zs & words & pl & rc & _ & Eq & _).
  now injection Eq.
Qed.

(** Conversion fixes the other half of the binding as well. *)
Lemma prefix frame prev j d child ys xs site zs words :
  origin frame prev j d child (BufferedOrigin.packet ys xs) site ->
  indirect_call_conv (call_function child) (site_result site) (site_args site) xs = Some (Converted zs words) -> ys = zs.
Proof.
  intros (i & p & u & q & D & c & receive & cfg & F & as_ & ws & pl & rc & _ & Eq & _ & _ & _ &
    (_ & (_ & _ & Conv & _) & _) & _) Other.
  injection Eq as -> ->. rewrite Conv in Other. now injection Other.
Qed.

(** The activation supplies one concrete account. The body must return
    for each compatible account, so the continuation can select this
    one without assuming that the machine has a unique history. *)
Theorem activate i p u j q D c prev d child bound receive site F ys words pl rc :
  let frame := Suspend i (S p) D c receive in let dst := active_world V j d in
  variadic_func (call_function child) = true ->
  bound = BufferedOrigin.packet ys (call_arguments child) ->
  Abi.lower_function (Abi.module_symbols (program (files j))) (call_function child) = Some pl ->
  Amd64StaticUsesLines.allocated_context (Abi.module_symbols (program (files j))) (call_function child) pl = Some rc ->
  MissEntry.entry dst (program (files j)) child (SelectCrossMap.live dst (kept F) (call_machine child) (call_memory child))
    (readonly F) site ys words rc ->
  receive = (fun y => exists o m, Receipt.receipt E (active_world V i D) (env (files i))
    (env (files j)) F d child (address_of (addr (files i)) (S p)) y site o m) ->
  (exists cfg, GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c prev d child site cfg F) ->
  origin frame prev j d child bound site /\ PacketRoot.adapter child = true /\
  forall v, actual frame prev j j d child bound v ->
    exists o m, ConvertedDelivery.returned E dst (env (files j)) site child (reason child) v o m.
Proof.
  intros frame dst Var Eq Plan Alloc Ready Reply [cfg Ask]. subst bound.
  assert (Here : origin frame prev j d child (BufferedOrigin.packet ys (call_arguments child)) site).
  { exists i,p,u,q,D,c,receive,cfg,F,ys,words,pl,rc. auto 8. }
  assert (Adapter : PacketRoot.adapter child = true).
  { destruct Ready as [(_ & Label & _) _]. unfold PacketRoot.adapter.
    unfold BufferEntry.label,Abi.public_object in Label. cbv zeta in Label |- *.
    destruct (Abi.adapter_return (fn_ret (call_function child))) eqn:R; [|discriminate].
    cbn in Label. rewrite Var in Label. injection Label as Lbl. now rewrite Var,<- Lbl,String.eqb_refl. }
  split; [exact Here|]. split; [exact Adapter|]. intros v All. specialize (All eq_refl).
  unfold at_label in All. rewrite Adapter in All. exact (proj2 All site Here).
Qed.

(** The receipt and the return address come from the same crossing.
    The caller resumes with its previous binding. *)
Theorem finish_with {loader} rest frame prev j d child bound site v :
  LinkedRows.environments L -> entry loader (owner frame) (saved frame) (parent frame) prev ->
  entry loader j d child bound -> origin frame prev j d child bound site -> PacketRoot.adapter child = true ->
  (forall s, origin frame prev j d child bound s -> exists o m, at_label j d child bound s child (reason child) v o m) ->
  StackWindow.full (BufferedOrigin.lender first) v ->
  locate (SelectReturn.caller_pc (call_machine child)) = Some (owner frame,resume frame) /\
  Spine.matched actual ((frame,prev)::rest) j j d child bound (owner frame) (resume frame) v.
Proof.
  intros Envs Parent Child Here Adapter All Full.
  pose proof Here as (i & p & u & q & D & c & receive & cfg & F & ys & words & pl & rc & -> & -> & Ask & _ & _ & Ready & Reply).
  destruct (All site Here) as (o & m & Out). unfold at_label in Out. rewrite Adapter in Out.
  pose proof (RemoteReceipt.leave_with (extra:=extra) raw locate units relocate V providers start first
    i p u j q D c prev d child site cfg F ys words rc receive v o m Envs Parent Child Ask Ready Reply Out Full) as [Paid _].
  split.
  - destruct Ask as (_ & _ & _ & _ & [Pc _] & xs & f & label & tag & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
      _ & _ & _ & _ & _ & _ & _ & Cont & _ & _ & [Ret _] & _). now rewrite Ret,Cont.
  - exists (Suspend i (S p) D c receive),prev,rest. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [exact Paid|]. intro. rewrite Adapter. split; [now exists site|exact All].
Qed.
Definition finish := @finish_with None.
End Image.

Section Compatibility.
Context {extra : list Values.ptr} {count:nat}.
Variable raw : Fin.t count -> file.
Variable locate : Z -> option (Fin.t count * nat).
Variable relocate : Fin.t count -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * Fin.t count).
Let shared := SharedExit.at_label (extra:=extra) raw V providers.
Let old := PushPlan.actual (extra:=extra) raw V providers.
Let new := actual (extra:=extra) raw locate relocate V providers shared.

(** Ordinary calls keep the original exit even at an adapter label. *)
Lemma ordinary frame prev j caller d child v :
  new frame prev j caller d child BufferedOrigin.ordinary v <->
  old frame prev j caller d child BufferedOrigin.ordinary v.
Proof. reflexivity. Qed.

(** A fixed packet still uses the fixed body result. *)
Lemma fixed frame prev j caller d child ys xs v : PacketRoot.adapter child = false ->
  new frame prev j caller d child (BufferedOrigin.packet ys xs) v <->
  old frame prev j caller d child (BufferedOrigin.packet ys xs) v.
Proof. intro Off. unfold new,actual. now rewrite Off. Qed.
End Compatibility.
