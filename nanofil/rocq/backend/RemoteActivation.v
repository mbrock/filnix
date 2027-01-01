(** The caller keeps its original arguments when a remote variadic
    adapter converts the named prefix. The suspended [[frame]] records
    the receipt for this call, including its original binding. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Semantics Steps ExternalMachine.
From Backend Require PointerRuntime ColdRequest.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectContext SelectImport SelectCrossEdge FunctionImage ImageViews ImageExtended FileCuts.
From Backend Require DirectManifest NextChoice BufferedOrigin NativeEntry SelectReturn DirectEntry DirectGrants
  Ownership StackWindow FixedActivation JointInvariant Indirect PacketRoot Push GenericMiss FromMiss BackingCarry
  BackingStep PointerDestination Eligible DirectInventory MissEntry SelectCrossMap Receipt LinkedIR BufferEntry
  PacketTransfer Amd64StaticUsesLines.
Import ListNotations.
Local Open Scope Z_scope.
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
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Hypothesis Good : forall i, built (files i).
Hypothesis Laws : forall i, view_laws files V i.
Section Loaded.
Context {loader : option ColdRequest.snapshot}.
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let history := explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Hypothesis Runtime : PointerRuntime.reached_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Hypothesis Initial : FixedActivation.admission (at_file V start) (files start) first.

(** Both initial entry conventions map the stack and thread header. *)
Lemma initial : BackingStep.stack_backed first.
Proof.
  unfold FixedActivation.admission in Initial. destruct (BufferedOrigin.fixed_buffer first).
  - destruct Initial as (_ & _ & _ & site & xs & (_ & _ & _ & _ & _ & _ & _ & _ & _ &
      words & K & ro & fr & _ & _ & Back & _) & _). exact Back.
  - exact (BackingStep.initial _ _ _ Initial).
Qed.

(** The machine reaches the child's actual label. The history retains
    the parent's binding and the child keeps both argument lists. *)
Theorem activate_with log rest i p u j q v D c how d child bound receive :
  let md := program (files j) in let f := call_function child in let dst := active_world V j d in
  DirectInventory.check (at_file V j) md (call_machine first) = true ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  history log rest i i D c how -> entry i D c how ->
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound ->
  Eligible.eligible md f = true -> setjmp_func f = false -> variadic_link dst md (addr (files j)) (fn_name f) f ->
  v = call_machine child /\ label_pc (code (files j)) (call_label child) = Some q /\
  history (into i p u j q::log) ((Suspend i (S p) D c receive,how)::rest) j j d child bound /\
  entry j d child bound /\ variadic_func f = true /\
  exists site F ys words pl rc,
    bound = BufferedOrigin.packet ys (call_arguments child) /\
    Abi.lower_function (Abi.module_symbols md) f = Some pl /\
    Amd64StaticUsesLines.allocated_context (Abi.module_symbols md) f pl = Some rc /\
    MissEntry.entry dst md child (SelectCrossMap.live dst (kept F) (call_machine child) (call_memory child))
      (readonly F) site ys words rc /\
    receive = (fun y => exists o t, Receipt.receipt (LinkedIR.E_link_roots extra L) (active_world V i D)
      (env (files i)) (env (files j)) F d child (address_of (addr (files i)) (S p)) y site o t) /\
    exists cfg, GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d child site cfg F.
Proof.
  intros md f dst Inventory (Run & _ & _ & op & suf & args & h & At & Step) Parent Entry Event Account Test Plain Link.
  destruct (GenericMiss.grounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Event) as (Machine & Pc & _).
  assert (Reached : history (into i p u j q::log) ((Suspend i (S p) D c receive,how)::rest) j j d child bound)
    by (eapply missed_call; eassumption).
  pose proof Event as (a & s & cfg & F & ys & words & fr & Ask & Conv & Eq & Bound & Bind & Reply).
  destruct Ask as (Line & _ & Route & _ & [Here Outside] & xs & g & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & Found & _ & _ & Label & _ & Raw & Cont & _ & [(_ & _ & Base & _ & Less & _) _] & (Ret & Low & Align & _ & Lim & TLS & _) & Reg & _).
  pose proof (execute files locate relocate start first log i p u _ _ _ h j q (Some (into i p u j q)) _ Run At Step) as Go.
  rewrite Line in At. injection At as <- <- <-.
  change (step files locate relocate i p h SelectIndirectLink.generic_line u = Some (next j q (Some (into i p u j q)),v)) in Step.
  assert (Eqv : v = call_machine child).
  { rewrite Machine. unfold step in Step. rewrite Route in Step. unfold enter_local in Step. destruct (_ && _)%bool; [|discriminate]. now injection Step. }
  split; [exact Eqv|]. split; [exact Pc|]. split; [exact Reached|]. subst v.
  assert (Ne : i <> j).
  { unfold foreign in Route. destruct (destination _ _ _ _ _ _) as [[k r]|]; [|discriminate]. destruct (Fin.eq_dec i k); [discriminate|]. congruence. }
  pose proof (find_fn_in _ _ _ Found) as Member.
  rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good j)))))) in Member.
  assert (Fn : call_function child = g) by now rewrite Eq,Raw.
  assert (Lab : call_label child = symbol) by now rewrite Eq,Raw.
  rewrite <- Fn in Member,Label. rewrite <- Lab in Label.
  destruct Entry as (_ & _ & _ & Honest & _ & Anchor & Frame & Space & _).
  apply child_facts in Account as [Account Roots].
  pose proof (proj1 (BackingCarry.carried_with files V _ _ _ _ _ _ _ _ _ _ _ _ _ initial Parent)) as Back.
  destruct (FromMiss.from_miss files locate relocate V L i p u j q D c how d child bound receive first (Good j) Inventory Anchor Back
    (requirements files V j d child (Laws j) Member (proj1 (proj1 Account))) Test Event) as (Next & Var & Packet).
  split; [|exact (conj Var Packet)].
  destruct Packet as (site & K & zs & ws & pl & rc & Bound' & _ & _ & [Source _] & _).
  assert (Adapter : PacketRoot.adapter child = true).
  { unfold PacketRoot.adapter. unfold BufferEntry.label,Abi.public_object in Label. cbv zeta in Label |- *.
    destruct (Abi.adapter_return (fn_ret (call_function child))) eqn:R; [|discriminate]. cbn in Label. rewrite Var in Label. injection Label as Lbl.
    now rewrite Var,<- Lbl,String.eqb_refl. }
  assert (Called : NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first j d child bound).
  { exists (into i p u j q::log),((Suspend i (S p) D c receive,how)::rest),q; auto. }
  split; [exact Called|].
  split; [exact Account|]. split.
  - split; [now rewrite Bound'|]. unfold BufferedOrigin.fixed_buffer. rewrite Adapter,andb_false_r. discriminate.
  - rewrite Base in Lim,TLS. assert (M : call_machine child = call_machine a) by now rewrite Eq.
    split; [apply (Runtime i j q D d child F thread bound Honest Pc); [right; rewrite Eq; exact Reg|exact Called]|]. split.
    + change (line_at (addr (files j)) (SelectReturn.caller_pc (call_machine child)) = None). rewrite M,Ret,Cont. exact (Outside j Ne).
    + split; [exact Next|]. split; [rewrite M;exact (DirectGrants.down _ _ _ Frame Lim TLS Low Less Align)|].
      assert (Buf : BufferedOrigin.buffered child = true) by (unfold BufferedOrigin.buffered;now rewrite Adapter).
      unfold BufferedOrigin.lender at 1 3. rewrite Buf. split.
      * intros v m Hist H ro arr Heap Auth x Range. apply (Space v m Hist H ro arr Heap Auth x).
        unfold PacketRoot.stack_end in *. rewrite StackWindow.machine_of_lender.
        destruct (PacketRoot.adapter (BufferedOrigin.lender c)), (PacketRoot.adapter (PacketTransfer.physical child));
          change (limit (call_machine child) - stack_slack <= x < stack (call_machine child) + 8 + 8 * 0) in Range; rewrite M in Range; lia.
      * split; [|split; [intro;exact (PointerDestination.variadic _ _ _ (Good j) Member Plain Test Link)|exact Roots]].
        intros v Full x Range. change (stack (call_machine child)+8 <= x < stack (call_machine child)+8+8*0) in Range. lia.
Qed.
End Loaded.
Definition activate := @activate_with None.
End Image.
