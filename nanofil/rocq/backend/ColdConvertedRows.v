(** A remote call uses the public adapter's checked listing. The private
    body keeps the converted arguments and the original caller's site. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require PointerRuntime ColdRequest.
From Backend Require Import Asm Regs Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRuntime SelectRep SelectCrossEdge FunctionImage ImageViews ImageExtended SelectRouting OpenLocated
  Amd64Compiled Amd64Labels Amd64AuditCompiler SelectDriver SelectImport Located SelectFamilies.
From Backend Require BufferedStoreRetained RemoteStore BufferedOrigin BufferedBase RemoteAllocation SelectAllocForm DirectManifest NextChoice Joint PacketRoot RootProvider JointInvariant
  JointPolicy LinkedIR ImageOrigin ImagePolicy SelectFastCall Ownership DirectGrants JointCallProof
  AdapterRows RemoteActual RemoteCursor MissEntry ConvertedExit ConvertedCut ConvertedDelivery BufferEntry
  SelectWindows SelectInv ImageLibraryLines Amd64StaticUsesLines SelectCursorForm RemoteSnapshot PacketTransfer
  DirectEntry Indirect FixedActivation LinkedRows Push GenericMiss Eligible RemoteJoint SelectReturn RemoteBranch RemoteLoad RemoteOffset.
Import ListNotations.
From Backend Require Import RemoteRows.
From Backend Require ColdConverted ColdLinked ColdActual.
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
Let E := ColdLinked.framed extra (NextChoice.links files owner).
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable fallback : id -> footprint -> function_call -> FileCall.exit_contract.
Let actual := ColdActual.actual (extra:=extra) raw locate relocate V providers fallback.
Section Loaded.
Context {loader : option ColdRequest.snapshot}.
Variable policy : forall i, footprint -> JointPolicy.policy raw locate relocate V providers i.
Let entry := JointInvariant.entry_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first.
Let mode i D how := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how (policy i D) Linked (Services i).
(** The entry item and the activation must name the same allocator
    context. Both come from lowering the same function in this file. *)
Theorem rows_with library provide {plain} marks dyn local i D c ys call pl rc p K ro words :
  let how := BufferedOrigin.packet ys (call_arguments c) in let md := program (files i) in let f := call_function c in
  (forall k, built (files k)) ->
  FixedActivation.admission (at_file V start) (files start) first ->
  Joint.checked_with raw units V providers locate relocate library provide marks dyn local = true ->
  DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_with (extra:=extra) (loader:=loader) raw units V providers locate relocate library plain marks start first ->
  entry i D c how -> label_pc (code (files i)) (call_label c) = Some p ->
  variadic_func f = true -> PacketRoot.adapter c = true -> MissEntry.entry (active_world V i D) md c K ro call ys words rc ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  Amd64StaticUsesLines.allocated_context (Abi.module_symbols md) f pl = Some rc -> simple md f = true ->
  ColdConverted.rows_with (extra:=extra) raw locate units relocate V providers Linked Services policy i D c ys call rc p.
Proof.
  intros how md f Good Initial Pass Grants Supply (Called & _ & _ & Honest & Out & _ & Frame & _ & _ & Link & _) At Var Test Ready Plan Ctx Simple.
  pose proof (proj1 Ready) as Source. pose proof (proj1 Source) as Member.
  pose proof (proj1 (proj2 (Supply i D c how Called Frame Source))) as Loans.
  pose proof (JointCallProof.helpers raw locate relocate V providers first i D c Grants Frame Member Loans) as Help.
  pose proof (RemoteRows.borrow_with (extra:=extra) raw locate units relocate V providers Linked Services policy i D c how Test Help) as Sites.
  destruct (Good i) as (Valid & [Plain Reads] & (os & Build & Code & Unique) & Env).
  pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as Check.
  unfold Joint.file_check_with in Check. apply andb_true_iff in Check as [_ Check]. fold owner files in Check,Build.
  rewrite Build in Check. apply andb_true_iff in Check as [_ Rows].
  destruct (AdapterRows.find_variadic raw V providers i os md c _ _ _ _ _ _ Rows Member Var) as (x & X & Fn & Act & Ok).
  destruct (SelectWindows.item_facts _ _ X) as (_ & _ & P & C & _). rewrite Fn in P,C. fold f in P,C.
  rewrite Plan in P. injection P as EqPlan. rewrite <- EqPlan,Ctx in C. injection C as EqCtx.
  refine (listing E (files i) (mode i D how) c ys call rc p os _ _ Code Out Sites _ _).
  { unfold supported,BufferedOrigin.lender,BufferedOrigin.buffered. rewrite Test. unfold loans,ImageOrigin.lender in Sites. rewrite Test in Sites. exact Sites. }
  intros a m Eq Policy Outside Site Support. fold owner files in Code,Unique,Link. rewrite Code in At,Unique.
  specialize (Link Test). rewrite Eq in Link.
  assert (Local : forall u target, line_at a (word_at u (get_reg Amd64Word.S64 RSI u)) = Some target -> stays m SelectFastCall.indirect_line u).
  { intros u target Hit. unfold stays. rewrite Policy. apply (AdapterRows.local_body files locate relocate i u target).
    rewrite Eq. exact Hit. }
  assert (Program : SelectInv.program_ok md (env (files i))) by exact (conj Valid (conj Plain (conj Reads (environment_base _ _ _ Env)))).
  destruct (AdapterRows.prepared_rows raw V providers i os md _ _ a m _ c _ p x Code eq_refl Test Honest Program Build Unique At Outside Site X Fn Act Ok Link Local)
    as (b & bs & im & ws & res & address & Prepared).
  refine (RemoteCursor.select E _ _ _ _ c ys call rc p os a m x b bs im ws res address _ (eq_sym EqCtx) Prepared _).
  refine (restart E _ _ os _ a m _ c ys call K ro words rc Build Program Outside Honest _ Ready Simple Unique Support).
  assert (TLS : tls (call_machine c) = tls (call_machine first)).
  { destruct Frame as [Same|(_ & Same & _)]; congruence. }
  unfold BufferedStoreRetained.pointer. rewrite TLS.
  unfold FixedActivation.admission in Initial. destruct (BufferedOrigin.fixed_buffer first).
  - exact (BufferedOrigin.pointer _ _ _ (proj1 (proj2 Initial))).
  - exact (SelectRuntime.pointer_stable _ _ _ Initial).
Qed.

(** The crossing must identify a checked body at the destination.
    The proof supplies the rows and restarts the private cuts itself. *)
Theorem missed_with library provide {plain} marks dyn local log rest i p u j q v D c how d child bound receive :
  let frame := Suspend i (S p) D c receive in let md := program (files j) in
  let f := call_function child in let dst := active_world V j d in let L := NextChoice.links files owner in
  let origin := RemoteActual.origin (extra:=extra) raw locate relocate V providers frame how j d child bound in
  (forall k, built (files k)) -> (forall k, view_laws files V k) ->
  forallb (fun k => DirectEntry.check V first k (program (files k))) (Ownership.enumerate count) = true ->
  PointerRuntime.reached_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first -> FixedActivation.admission (at_file V start) (files start) first ->
  LinkedRows.environments L ->
  Joint.checked_with raw units V providers locate relocate library provide marks dyn local = true ->
  DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_with (extra:=extra) (loader:=loader) raw units V providers locate relocate library plain marks start first ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first log rest i i D c how ->
  entry i D c how -> GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
  child_account files V L first extra j child bound ->
  Eligible.eligible md f = true -> setjmp_func f = false -> variadic_link dst md (addr (files j)) (fn_name f) f ->
  simple md f = true ->
  ColdConverted.inv_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first Linked Services fallback policy
    ((frame,how)::rest) j j d child bound q v /\
  exists site, origin site /\ forall t, actual frame how j j d child bound t ->
    exists o m, ConvertedDelivery.returned E dst (env (files j)) site child
      (Returned (SelectReturn.caller_pc (call_machine child))) t o m.
Proof.
  intros frame md f dst L origin Good Laws Check Runtime Initial Envs Pass Grants Supply Cross Parent Entry Event Account Test Plain Link Simple.
  pose proof (proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) Check j (Ownership.full _ j))) as [Inventory _].
  refine (ColdConverted.missed_with (extra:=extra) raw locate units relocate V providers start first Linked Services fallback policy
    log rest i p u j q v D c how d child bound receive Good Laws Inventory Runtime Initial Envs Cross Parent Entry Event Account Test Plain Link _).
  intros site ys pl rc K ro words Here Eq Child At Var Adapter Ready Plan Ctx. rewrite Eq in Child.
  exact (rows_with library provide marks dyn local j d child ys site pl rc q K ro words Good Initial Pass Grants Supply Child At Var Adapter Ready Plan Ctx Simple).
Qed.
End Loaded.
End Image.
