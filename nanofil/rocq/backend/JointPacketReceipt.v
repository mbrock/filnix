(** A packet can return to a caller that entered through a different
    [[fast-generic-convention|adapter]]. The checked call fixes the
    type of the result and the arguments that the callee binds. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews SelectDriver SelectImportLane.
From Backend Require BufferedOrigin BufferedEvent PacketRoot JointFamilies DirectManifest NextChoice Joint
  ViewTransport LinkedIR LinkedExact LinkedRows ThroughPacket ExitHistory PacketManifest NextBranch LinkedPacket
  MarkCall MarkRoute Ownership LibraryOffer.
From Backend Require Import SelectFamilies Amd64Compiled.
From Backend Require JointReceipt.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable mark : id -> bool.
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Hypothesis Built : forall i, built (files i).
Hypothesis Pass : Joint.JointChecked raw units V providers locate relocate library provide mark = true.

(** The provider scan skips local aliases. We recover the checked
    call instruction to show that this name cannot be such an alias. *)
Lemma remote i site b f block dst :
  L (env (files i)) (site_name site) = Some (dst,callee b) ->
  table (files i) (site_name site) = Some b -> fast_object (shared_world V) (site_name site) = None ->
  PacketManifest.providers_ok raw units V providers locate relocate = true ->
  In (IFunc f) (program (files i)) -> In block (fn_blocks f) ->
  In (Call (site_result site) (Global (site_name site)) (site_args site)) (b_insts block) ->
  fn_name (callee b) = site_name site /\ NextChoice.shape (ge_module dst) (callee b) site = true /\
  exists sig, Abi.call_signature (site_result site) (site_args site) = Some sig.
Proof.
  intros Link Row Miss Scan F B I. set (n := site_name site) in *.
  unfold L,NextChoice.links in Link. destruct (find_fn (env (files i)) n) eqn:NoneHere; [discriminate|].
  destruct (owner n) as [j|] eqn:Owner; [|discriminate]. cbv zeta in Link.
  destruct (find_fn (env (files j)) n) as [[g|]|] eqn:Found; try discriminate. injection Link as Eq _. subst dst.
  unfold find_fn in NoneHere. rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Built i)))))) in NoneHere.
  destruct (find_direct _ _) eqn:Direct; [discriminate|].
  assert (Alias : find_alias n (program (files i)) = None).
  { pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as H.
    unfold Joint.file_check in H. apply andb_true_iff in H as [_ H].
    destruct (force_pieces _) as [os|]; [|discriminate]. apply andb_true_iff in H as [_ H].
    destruct (MarkCall.checked_call _ _ _ _ _ _ H F B I (MarkCall.named _ _ _)) as (p & pl & rc & ord & eb & off & idx & a & Act & S).
    set (x := Item p f pl rc (Instruction ord eb off (EPlain idx (PAbi a)))) in *.
    unfold Joint.selected in S. apply andb_true_iff in S as [_ S]. unfold Joint.choose_route in S.
    fold files owner in S. destruct (_ && fam_free _ x) eqn:Free.
    - apply andb_true_iff in Free as [_ Free].
      destruct (MarkRoute.external_call _ _ _ idx p f pl rc ord eb off true _ Act Free) as (? & ? & ? & ? & ? & _ & _ & Alias & _). exact Alias.
    - destruct (Joint.outside _ x) eqn:Out.
      + destruct (MarkRoute.external_call _ _ _ idx p f pl rc ord eb off false _ Act Out) as (? & ? & ? & ? & ? & _ & _ & Alias & _). exact Alias.
      + pose proof (MarkRoute.local_refused _ _ _ idx p f pl rc ord eb off (provide i) os _ Act Direct) as No.
        exfalso. apply Bool.diff_true_false. rewrite <- No. symmetry. apply orb_true_iff.
        apply orb_true_iff in S as [Other|Local]; [now left|right; now apply andb_true_iff in Local as [Local _]]. }
  pose proof (DirectManifest.inspect raw (PacketManifest.provided raw units V providers locate relocate) i n f block _ _ Scan F B I) as R.
  change (find_direct n (program (raw i)) = None) in Direct. change (find_alias n (program (raw i)) = None) in Alias.
  unfold PacketManifest.provided in R. fold owner in R. rewrite Owner,Miss,Direct,Alias in R.
  destruct (PacketManifest.packet_site raw V providers locate relocate i site R) as (sig & _ & Test).
  destruct (NextBranch.positions raw owner locate relocate V i site sig Test) as (e & s & At & Send).
  destruct (NextBranch.static raw owner locate relocate V i site sig e s Built Test At Send)
    as (k & binding & point & r & obj & Hit & _ & _ & Own & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Name & _) & _ & _ & Shape & _ & _ & _ & _ & _ & _ & _ & _ & Code).
  fold n in Own,Hit. fold files in Hit. rewrite Owner in Own. injection Own as <-. rewrite Row in Hit. injection Hit as <-.
  split; [exact Name|]. split; [|now exists sig]. change (NextChoice.shape (ge_module (env (files j))) (callee b) site = true).
  rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Built j)))))). exact Shape.
Qed.

(** The physical argument cells agree with the provider's fixed
    prefix. The caller can therefore accept the adapter's result
    without converting any of those arguments. *)
Theorem packet : JointFamilies.PReturn raw locate units relocate V providers start first.
Proof.
  intros i D c how j q p u site b xs m F thread d r v k child Envs Scan
    (_ & _ & _ & _ & _ & _ & _ & Space & Within & _) _ _ _ (Link & _ & Found & Label & _) Ask (o & last & Done) Full.
  set (w := active_world V i D). fold files in k.
  pose proof (Within v Full) as Slots. split; [exact Slots|].
  assert (Request : exists h, BufferedOrigin.generic_ask w (program (files i)) (addr (files i)) (table (files i)) c h site b xs m p u F thread d).
  { destruct Ask as [A|[_ A]]; [exists BufferedOrigin.ordinary|now exists how].
    apply BufferedOrigin.generic_ask_fixed; [|exact A].
    destruct A as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ready & _) & _).
    exact (BufferedEvent.fixed _ _ _ Ready). }
  destruct Request as (h & Row & Miss & (f & block & InF & InB & I) & _ & _ & _ & _ & _ & _ & _ & Cont & _ & Valid & [Prov Cells] & Enter & Reg).
  destruct (JointReceipt.lender _ _ _ _ _ _ Prov Space) as (Roots & Room & Base & Loan & Survive).
  destruct (remote i site b f block _ Link Row Miss Scan InF InB I) as (Name & Shape & sig & Code).
  unfold NextChoice.shape,NextChoice.allowed in Shape. rewrite !andb_true_iff in Shape.
  destruct Shape as [[[[[[Var _] Pre] _] _] _] _].
  destruct (NextChoice.prefix_sound _ _ Pre) as [Ret [[Len _] [Same _]]].
  assert (Adapter : PacketRoot.adapter child = true).
  { unfold PacketRoot.adapter,child. cbn [call_function call_label invoke]. rewrite Var,Label,Name,String.eqb_refl. reflexivity. }
  assert (Pc : SelectReturn.caller_pc (call_machine child) = k) by exact (eq_trans (proj1 Enter) Cont).
  unfold PacketDriver.result,SharedExit.at_label,BufferedOrigin.fixed_buffer in Done. rewrite Adapter,Bool.andb_false_r,Pc in Done. destruct Done as [Result Book].
  pose proof (ViewTransport.packet_returned V d j i _ _ _ _ _ _ _ Result) as Report.
  unfold PacketRoot.result in Report. rewrite Adapter in Report.
  unfold buffer_args in Len. rewrite length_map in Len.
  pose proof (LinkedExact.converted _ _ _ _ _ Len (LinkedExact.equal_result _ _ _ Ret Code)
    (LinkedPacket.wire _ _ _ _ _ _ _ Same Cells)) as Conv.
  destruct (ThroughPacket.through_by L w (BufferedOrigin.lender c) child F thread d (env (files i)) (env (files j)) site k v o last m _
    Envs Link Name Found Ret Conv Roots Room Slots Base Loan Valid Enter Survive Reg (ExitHistory.begin _ _ m) (Book k eq_refl) Report)
    as (Delivery & Accepted & Paid & _).
  exists o,last. exact (conj Delivery (conj Accepted Paid)).
Qed.
End Image.
