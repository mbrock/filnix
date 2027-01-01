(** A caller recovers the stack words it lent to the child. An
    [[fast-generic-convention|adapter]] lends no incoming stack arguments,
    even when its source function declares many parameters. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectRetained SelectContext SelectFramedSafety SelectImport SelectCrossProtect
  SelectCrossEdge FunctionImage ImageViews SelectFileExit.
From Backend Require BufferedOrigin BufferedEvent ColdOrigin PacketRoot PacketTransfer JointFamilies DirectManifest
  NextChoice HitReturn ViewTransport LinkedIR LinkedExact LinkedRows History ThroughExit.
From Backend Require MissScan SharedExit ThroughPacket ColdLinked ColdProduce.
Local Open Scope Z_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Lemma lender w md c how F child : BufferedOrigin.provenance w md c how F child -> PacketRoot.stack_space w (BufferedOrigin.lender c) ->
  let o := BufferedOrigin.lender c in
  (exists K,caller_roots w K (call_machine o) (call_memory o)) /\ stack_space w o /\
  outer F = call_machine o /\ loan F = lent o /\ surviving (call_machine o) (call_machine child).
Proof.
  intros (_ & Src & Base & Loan & _ & Survive & _) Space o.
  pose proof (entry_frames _ _ _ (MissScan.preserve _ _ _ _ Src)) as Roots.
  unfold o,BufferedOrigin.lender,BufferedOrigin.lent in *. destruct (BufferedOrigin.buffered c) eqn:B.
  - split; [exact Roots|]. split; [|exact (conj Base (conj Loan Survive))].
    unfold PacketRoot.stack_space,PacketRoot.stack_end in Space.
    destruct (PacketRoot.adapter (PacketTransfer.physical c)); exact Space.
  - unfold BufferedOrigin.buffered in B. apply orb_false_iff in B as [Ad _].
    unfold PacketRoot.stack_space,PacketRoot.stack_end in Space. rewrite Ad in Space.
    exact (conj Roots (conj Space (conj Base (conj Loan Survive)))).
Qed.

Section Image.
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
Definition report_with {loader} E := forall i D c how,
  JointFamilies.Returns.direct_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first i D c how E.
Definition report := @report_with None.

(** A positive signature rules out the adapter entry. We use the
    memory after local cleanup both for the caller's restored frame
    and for the linked IR step. *)
Theorem direct_with {loader} E (Erase : LinkedIR.includes E (LinkedIR.E_link_roots extra L))
    (Close : ThroughPacket.closes L E) : report_with (loader:=loader) E.
Proof.
  intros i D c how j q p u site b xs m F thread d name v k child Envs
    (_ & _ & _ & _ & _ & _ & _ & Space & Within & _) _ _ [Link _] Ask (o & last & Done) Full.
  set (w := active_world V i D). fold files L in Link. fold files in k.
  pose proof (Within v Full) as Slots. split; [exact Slots|].
  assert (Found : find_fn (env (files j)) (site_name site) = Some (Semantics.Defined (callee b))).
  { unfold L,NextChoice.links in Link. fold owner in Link. destruct (find_fn _ _); [discriminate|].
    destruct (owner (site_name site)) as [dst|]; [|discriminate]. cbv zeta in Link.
    destruct (find_fn _ _) as [[g|]|] eqn:Find; try discriminate. injection Link as Eq G.
    change (find_fn (env (raw j)) (site_name site) = Some (Semantics.Defined (callee b))). now rewrite <- Eq,<- G. }
  assert (Request : exists h, BufferedOrigin.direct_ask w (files i) c h site b xs m p u F thread d name).
  { destruct Ask as [A|[_ A]]; [exists BufferedOrigin.ordinary|now exists how].
    destruct A as (Row & Outside & Name & Ret & Params & Sig & At & Len & Zero & Cont & Wire & Floor & Valid & Enter & Prov & Reg).
    do 14 (split; [assumption|]). split; [|exact Reg]. apply BufferedOrigin.fast_fixed; [|exact Prov].
    exact (BufferedEvent.fixed _ _ _ (proj1 (proj2 Prov))). }
  destruct Request as (h & _ & _ & Name & Sig & Params & (tag & Code & _ & Label) & _ & _ & _ & Cont & _ & _ & Valid & Enter & [Prov _] & Reg).
  destruct (lender _ _ _ _ _ _ Prov Space) as (Roots & Room & Base & Loan & Survive).
  assert (Plain : PacketRoot.adapter child = false).
  { unfold PacketRoot.adapter,child. cbn [call_function call_label invoke]. rewrite Label,Name.
    apply andb_false_iff. right. apply String.eqb_neq,not_eq_sym,BufferedEvent.symbols. exact (BufferedEvent.positive _ _ _ Code). }
  assert (Pc : SelectReturn.caller_pc (call_machine child) = k) by exact (eq_trans (proj1 Enter) Cont).
  pose proof (ImageExtended.fixed_child b xs m u k _ _ _ _ Code Label) as Agree.
  unfold ImageExtended.agrees in Agree. fold child in Agree.
  unfold SharedExit.at_label_by,BufferedOrigin.fixed_buffer in Done. rewrite Agree,Plain,Pc in Done.
  destruct Done as (ls & [_ Finish] & Book). destruct (Finish k eq_refl) as (t & Given & Fit & Typed & Pop).
  pose proof (ViewTransport.transport V d j i _ _ _ _ _ _ _ Given) as Moved.
  exists o,t. split; [exact (HitReturn.restore_by E w _ child F thread d _ k v o t Roots Room (fun _ => Slots) Base Loan Valid Enter Survive Reg Moved)|].
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bytes & _ & Empty & Args & _).
  destruct Given as (fr & fuel & ir & K & ro & arr & Frame & Neg & Path & Stack & Final & _ & Clean & _).
  assert (Effect : E (env (files i)) site xs m o t).
  { refine (Close _ _ _ _ _ _ _ _ Link Name Found _).
    apply (proj2 (LinkedExact.exact_abi _ _ _ site xs _ _ _ tag Sig Params Code Args)).
    exists fr,fuel,ir,o. do 6 (split; [assumption|]).
    destruct (Typed _ Sig) as [ys Packet]. destruct (site_result site),o; try contradiction; reflexivity. }
  pose proof (LinkedRows.E_link_boundary_roots extra _ _ _ _ _ _ _ Envs (Erase _ _ _ _ _ _ Effect) Bytes Empty Fit (Typed _ Sig)) as Bound.
  split; [exact (conj Effect (fun _ => Bound))|].
  exact (History.finish w _ _ _ _ (ThroughExit.refund w _ _ _ _ (Book k eq_refl) Pop (LinkedIR.lifetimes _ _ _ _ Bound)) Pop).
Qed.
Definition direct_by := @direct_with None.
Corollary direct : JointFamilies.DReturn (extra:=extra) raw locate units relocate V providers start first.
Proof. exact (direct_by _ (fun _ _ _ _ _ _ h => h) (LinkedIR.compiled_return_roots extra L)). Qed.
Corollary framed_with {loader} : report_with (loader:=loader) (ColdLinked.framed extra L).
Proof. exact (direct_with _ (ColdLinked.linked extra L) (ColdProduce.compiled extra L)). Qed.
Definition framed_direct := @framed_with None.
End Image.
End PrivateRoots.
