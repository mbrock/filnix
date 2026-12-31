(** The adapter for free clears both words of the result cell. We show
    that its existing return contract supplies the library reply even
    when the caller expects a value. Only a live heap object can lose
    its bounds, so the caller keeps every other row it needs. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine Runtime.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Gimso SelectRep SelectRuntime SelectContext SelectGenericSend SelectIndirectLink SelectImport SelectFramedSafety
  OpenIR SelectCrossEdge FunctionImage ImageViews OutsideRow SelectFreeDelivery SelectLibrary SelectImportLane.
From Backend Require LinkedIR LinkedRows SelectBank SelectCall SelectAdapterStep SelectDynamicForm SelectResult.
Import ListNotations.
Local Open Scope Z_scope.
Definition scalar d := match d with CVoid | CResult _ (P|W|L|Double) => True | _ => False end.
Lemma decoded rc op idx d p sig args size cells need results :
  SelectDynamicForm.decode op = Some (idx,d,p,sig,args,size,cells,need,results) -> scalar (binding_of rc d).
Proof.
  intro Dec. apply SelectDynamicForm.decode_spec in Dec as (_ & _ & Shape).
  destruct d as [[[n|]|n]|lane n|]; try (destruct lane); try contradiction; try exact I.
  cbn [binding_of SelectResult.result_binding SelectCall.destination_result]. destruct (temp_is_w rc n); exact I.
Qed.
Definition zero d := match d with CResult _ k => Ret (SelectAdapterStep.receive k 0 CNone) | _ => RetVoid end.
Lemma boundary s m p t : scalar (site_result s) -> LocatedMemory.canonical_memory m ->
  freed_empty (m_regions m) -> free_res (WPtr p) m = Some (ok,t) -> objects_fit (m_regions t) ->
  LinkedIR.boundary s m (zero (site_result s)) t.
Proof.
  intros Shape Canon Empty Free Fit.
  assert (Book : LinkedRows.book m t []).
  { apply LinkedRows.lifetime_book; [exact (free_res_lifetime _ _ _ _ Free)| |exact Empty].
    intros b r At. pose proof (free_res_keeps_ids _ _ _ _ Free b ltac:(congruence)).
    destruct (object_region b (m_regions t)); [eauto|contradiction]. }
  constructor.
  - intros a. rewrite (proj1 (free_res_retention _ _ _ _ Free)). apply Canon.
  - destruct (site_result s) as [|d k|]; try contradiction; [now exists []|].
    exists [SelectAdapterStep.receive k 0 CNone]. destruct k; try contradiction; vm_compute; repeat split; easy.
  - exact (conj Fit (LinkedRows.empty_rows _ _ _ Book)).
  - exact (LinkedRows.kept_ids _ _ _ Book).
  - now apply LinkedRows.close_book.
Qed.
Theorem bridge E ge w origin F D c u p v t thread s words :
  let m := call_memory c in let args := site_args s in let r := site_result s in
  outer F = call_machine origin -> mapped (call_machine c) = mapped u -> top (call_machine c) <> 0 ->
  valid_context w F c -> entered_generic F w c args -> registered_generic w thread c F D ->
  site_name s = free_name -> ge_free ge = free_res -> fn_ret (call_function c) = RVoid -> scalar r ->
  indirect_call_conv (free_signature free_name) r args (call_arguments c) = Some (Converted [WPtr p] words) ->
  adapter_return w origin F D c u p v t ->
  library_delivery F (rebind w D) c (continuation F) v s (zero r) t /\
  LinkedIR.accepted (effect E) ge s (call_arguments c) m (zero r) t.
Proof.
  intros m args r Base Map NZ Valid Enter Reg Name Ge Void Shape Conv Return.
  destruct (delivered w origin F D c u p v t args thread Base Map NZ Valid Enter Reg Return)
    as (Lock & Links & Heap & Back & Limit & Slots & Held).
  destruct Return as (Free & _ & _ & Rest & _ & Clear & Size & Cell & _).
  destruct (first_lower _ _ _ _ _ _ _ Enter Conv) as [lw Root].
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & Old & _ & _ & _ & _ & Canon & Fit & Empty & _).
  split.
  - exists (kept F),(readonly F),(arrays F). split; [reflexivity|]. split; [exact Rest|]. split; [exact Links|].
    split; [now apply SelectCall.clear_bit|]. split.
    + exists RetVoid. split; [now apply exact_space|]. exists 0,0,CNone. split; [exact Cell|].
      split; [apply SelectFlow.null_home; reflexivity|]. rewrite Void. split; [now repeat split|].
      unfold r in *. destruct (site_result s); easy.
    + exact (conj Heap (conj Lock (conj Back (conj Limit (conj Slots (conj Held
        (SelectBank.freeing (rebind w D) _ _ (free_res_lifetime _ _ _ _ Free)))))))).
  - split.
    + unfold effect. rewrite Name,Ge. exists p,words. auto.
    + intros _. apply (boundary s m p t Shape Canon Empty Free).
      refine (proj1 (SelectFreeHeap.bounds_after _ _ _ _ _ (arrays F) _ _ _ Root _ Free Fit Empty)).
      apply (SelectContext.storage _ _ _ _ _ _ _ Old); [reflexivity|intros; now split].
Qed.
