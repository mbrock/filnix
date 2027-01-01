(** A signature miss preserves the sender's original packet and chooses
    a converted prefix for the provider. The collector can discard
    garbage before the provider reads the packet because every pointer
    it receives has a source among the live [[root]]s.
    No top-level theorem uses this entry proof yet. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine Steps.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime
  SelectContext SelectFramedSafety SelectImport SelectCrossEntry SelectCrossEdge FunctionImage ImageViews SelectIndirectLink.
From Backend Require GenericMiss BufferedOrigin BufferEntry BufferCells SelectPacket SelectStack Amd64StaticUsesLines
  SelectCrossMap SelectVariadicDepth DirectInventory Receipt LinkedIR.
From Backend Require Import Eligible MissEntry BackingStep MissHeap MissBody.
Import ListNotations.
Local Open Scope Z_scope.

(** The return address fits below the old stack pointer and misses the
    thread header, so the child reads the same stack limit. *)
Lemma pushed u k : let s := push_address u k in 8 <= stack u ->
  limit s - stack_slack + 8 <= stack s ->
  (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) ->
  stack s + 8 <= size_modulus S64 /\ limit s = limit u.
Proof.
  intros s Low Floor Sep. assert (SP : stack s = stack u - 8) by now apply SelectStack.pushed_stack.
  pose proof (get_reg_range S64 RSP u) as Range. fold (stack u) in Range.
  split; [lia|]. change (limit (push_address u k) = limit u). unfold limit. rewrite SelectStack.pushed_tls.
  change (read_at S64 (write_at S64 (bytes u) (wrap S64 (stack u - 8)) k) (tls u) = read_at S64 (bytes u) (tls u)).
  apply read_write_at_apart. change (tls u + 8 <= wrap S64 (stack u - 8) \/ wrap S64 (stack u - 8) + 8 <= tls u).
  assert (T : tls s = tls u) by apply SelectStack.pushed_tls. rewrite wrap_small by lia. lia.
Qed.

(** Conversion fails if any named parameter has no argument. *)
Lemma enough f r args xs ys words : indirect_call_conv f r args xs = Some (Converted ys words) ->
  (List.length (fn_params f) <= List.length args)%nat.
Proof.
  unfold indirect_call_conv. cbv zeta. rewrite length_map.
  destruct (Nat.ltb_spec (List.length args) (List.length (fn_params f))); [discriminate|lia].
Qed.

(** The provider checks its signature once. The call site checks the
    classes of the words it actually sends. *)
Lemma classes_ok f site : classes f = true -> BufferEntry.check f site = true ->
  Forall (fun p => In (fst p) [W;L;P]) (fn_params f) /\
  Forall (fun a => In (SelectPacket.arg_class a) [W;L;P]) (buffer_args (site_args site)) /\
  In (fn_ret f) [RVoid;RClass W;RClass L;RClass P].
Proof.
  unfold classes,BufferEntry.check. rewrite !andb_true_iff. intros [Params Result] [[[[_ Args] _] _] _].
  split.
  - apply Forall_forall. intros [k n] InP. apply forallb_forall with (x:=(k,n)) in Params; [|assumption].
    destruct k; cbn in Params |- *; intuition discriminate.
  - split.
    + apply Forall_forall. intros a InA. apply in_map_iff in InA as ([k x] & <- & H).
      apply forallb_forall with (x:=k) in Args; [|apply in_map_iff;now exists (Arg k x)].
      destruct k; cbn in Args |- *; intuition discriminate.
    + destruct (fn_ret f) as [|k| |]; try destruct k; cbn in Result |- *; intuition discriminate.
Qed.

(** The provider starts with the live roots. Its continuation uses the
    same call site and suspended [[frame]] that supplied the packet. *)
Theorem from_miss {extra : list Values.ptr} {count : nat} (files : Fin.t count -> file) locate relocate
    (V : @views count) L i p u j q D origin how D' c bound receive root :
  let md := program (files j) in let f := call_function c in
  let w := active_world V i D in let dst := active_world V j D' in
  built (files j) ->
  DirectInventory.check (at_file V j) md (call_machine root) = true ->
  DirectInventory.anchor w root origin -> BackingStep.stack_backed origin -> local_requirements dst md c ->
  eligible md f = true ->
  GenericMiss.miss_roots files locate relocate V L extra i p u j q D origin how D' c bound receive ->
  DirectInventory.anchor dst root c /\ variadic_func f = true /\
  exists site F ys words pl rc,
    bound = BufferedOrigin.packet ys (call_arguments c) /\
    Abi.lower_function (Abi.module_symbols md) f = Some pl /\
    Amd64StaticUsesLines.allocated_context (Abi.module_symbols md) f pl = Some rc /\
    entry dst md c (SelectCrossMap.live dst (kept F) (call_machine c) (call_memory c))
      (readonly F) site ys words rc /\
    receive = (fun v => exists o t, Receipt.receipt (LinkedIR.E_link_roots extra L) w
      (env (files i)) (env (files j)) F D' c (address_of (addr (files i)) (S p)) v site o t) /\
    exists cfg, GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D origin how D' c site cfg F.
Proof.
  cbn zeta.
  intros Built Checked Anchor Space Locals Test (raw & site & cfg & F & ys & words & fr & X & Conv & -> & -> & Frame & ->).
  cbn [BufferedOrigin.with_arguments call_function] in Test. unfold eligible in Test.
  rewrite !andb_true_iff in Test. destruct Test as [[[[Var No] Sep] Classes] Depth].
  rewrite Var in Locals |- *. destruct raw as [symbol f xs m s].
  cbn [call_function call_arguments call_label call_memory call_machine BufferedOrigin.with_arguments] in *.
  pose proof X as (_ & _ & _ & (_ & Push & _) & _ & zs & g & sym & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & Found & _ & Check & Label & _ & Child & _ & Valid & Generic & Enter & Reg & Bound).
  injection Child as E1 E2 E3 E4 E5. subst sym g zs s.
  set (k := address_of (addr (files i)) (S p)) in *.
  set (child := mkFunctionCall symbol f xs m (push_address u k)) in *.
  set (md := program (files j)) in *.
  pose proof (enough _ _ _ _ _ _ Conv) as Enough.
  destruct (BufferCells.bind F _ child site Check Enough Enter) as (ys' & words' & Cells).
  pose proof Cells as (_ & _ & Conv' & Count & _ & Rest). change (indirect_call_conv f (site_result site) (site_args site) xs = Some (Converted ys' words')) in Conv'.
  rewrite Conv in Conv'. injection Conv' as <- <-.
  pose proof (BackingStep.push _ _ _ _ _ _ _ Space Generic Enter) as Back.
  pose proof (collect V D D' i j _ _ _ F child _ _ (proj1 Generic) Enter Valid Reg Label) as Heap.
  destruct (MissBody.body V D D' i j md _ _ _ F child _ root (proj1 Generic) Enter Checked Anchor Locals Label Back Heap) as [Next [Body Preserve]].
  split; [exact Next|]. split; [exact Var|].
  pose proof (find_fn_in _ _ _ Found) as Member.
  rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 Built))))) in Member.
  assert (LiveCells : BufferEntry.cells (active_world V j D') child
    (SelectCrossMap.live (active_world V j D') (kept F) (call_machine child) m) (readonly F) site ys words).
  { split; [exact Check|]. split; [exact Enough|]. split; [exact Conv|]. split; [exact Count|].
    split; [exact (MissHeap.packet V D D' i j child (kept F) (readonly F) _ (proj2 Generic))|exact Rest]. }
  unfold required in Depth. destruct (Abi.lower_function (Abi.module_symbols md) f) as [pl|] eqn:Plan; [|discriminate].
  destruct (Amd64StaticUsesLines.allocated_context _ _ _) as [rc|] eqn:Ctx; [|discriminate].
  apply Z.leb_le in Depth. exists site,F,ys,words,pl,rc. split; [reflexivity|]. split; [reflexivity|]. split; [exact Ctx|].
  split; [|split; [reflexivity|now exists cfg]]. split.
  - split; [exact Member|]. split; [exact Label|]. split; [change (xs = if variadic_func f then xs else ys);now rewrite Var|]. split; [exact Body|]. split; [exact Preserve|].
    exists site,words,(SelectCrossMap.live (active_world V j D') (kept F) (call_machine child) m),(readonly F),fr.
    split; [exact LiveCells|exact Frame].
  - split; [exact LiveCells|]. destruct (classes_ok _ _ Classes Check) as [P0 [A0 R0]].
    split; [exact P0|]. split; [exact A0|]. split; [exact R0|]. split; [change (local_objects f = []);destruct (local_objects f); [reflexivity|discriminate]|].
    split; [exact Sep|]. pose proof Enter as (_ & Floor & Align & _). split; [exact Align|].
    destruct (pushed u k Push Floor (proj1 (proj2 Back))) as [SP Lim].
    split; [exact SP|]. split; [unfold child;cbn [BufferedOrigin.with_arguments call_machine];rewrite Lim;exact Bound|]. split; [exact Depth|]. split; [exact Back|exact Heap].
Qed.
