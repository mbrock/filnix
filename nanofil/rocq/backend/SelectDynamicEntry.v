(** The adapter calls the implementation named by the function object.
    We recover that label from the lowering plan and show that each
    stack parameter has a slot within the adapter's reservation. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Steps Dominance.
From Backend Require Import Asm Plan Layout Regs Amd64ProcedureLoop Amd64Labels Amd64StaticUsesLines
  Amd64Survives Amd64AuditCompiler Amd64Compiled SelectLayout SelectDriver SelectWindows SelectRep
  SelectCallee SelectPacket SelectHomes SelectFunctionGet SelectPollStep.
From Backend Require SelectMixedWire SelectDynamicForm SelectInvoke.
Import ListNotations.
Local Open Scope nat_scope.

Lemma body_target os md n g tag need ws res pl rc :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  find_direct n md = Some (Defined g) -> function_ok md n = true ->
  Abi.public_object g = Some (FastAndGeneric tag need ws res) ->
  Abi.lower_function (Abi.module_symbols md) g = Some pl -> allocated_context (Abi.module_symbols md) g pl = Some rc ->
  SelectDynamicForm.generic_inputs g = true ->
  (match fn_ret g with RVoid | RClass (W | L | P) => true | _ => false end) = true ->
  (Forall (fun p => In (fst p) [W;L;P]) (fn_params g) \/ map fst (fn_params g) = [P;Double]) /\
  In (fn_ret g) [RVoid;RClass W;RClass L;RClass P] /\
  ((stack_words g <= 0)%Z -> forall i, ~ In (LocStack i) (inputs g)) /\
  exists i, let y := Item i g pl rc Entry in
    In y (items md) /\ listing os i g pl rc /\ label_pc (output_lines os) (impl_symbol tag (name_text n)) = Some (start os y) /\
    cuts os md (start os y) = true.
Proof.
  intros Built Unique Find Ok Object Lower Alloc Types Ret.
  unfold function_ok in Ok. rewrite Find in Ok. destruct (Abi.getter_target _ _); try discriminate.
  rewrite andb_true_iff,name_eqb_true,negb_true_iff in Ok. destruct Ok as [Name Simple].
  split.
  { apply orb_true_iff in Types as [Types|Both].
    - left. rewrite forallb_forall in Types. apply Forall_forall. intros p At. specialize (Types p At). destruct (fst p); cbn; intuition discriminate.
    - right. apply andb_true_iff in Both as [Eq _]. now apply SelectInvoke.same_classes_eq. }
  split; [destruct (fn_ret g) as [[]| |ks|]; cbn; intuition discriminate|]. split.
  { intros Fits i At. destruct (SelectMixedWire.wire_layout (Abi.fast_params (fn_params g))) as (_ & _ & _ & _ & Slots).
    specialize (Slots i At). change (0 <= i /\ 8*i+8 <= stack_bytes (stack_words g))%Z in Slots.
    unfold stack_bytes,sixteen in Slots.
    assert ((stack_words g+1)/2 < 1)%Z by (apply Z.div_lt_upper_bound; lia). lia. }
  assert (Sig : pl_sig pl = tag).
  { clear -Lower Object. unfold Abi.public_object in Object. destruct (Abi.adapter_return _); [|discriminate].
    destruct (variadic_func g); [discriminate|]. destruct (Abi.signature _ _) as [sg|] eqn:Sig; [|discriminate].
    destruct (Z.eqb sg Abi.never_signature); [discriminate|]. injection Object as <- _ _ _.
    unfold Abi.lower_function in Lower. rewrite Sig in Lower.
    repeat match type of Lower with context [match ?x with Some _ => _ | None => _ end] => destruct x; [|discriminate] end.
    injection Lower as <-. reflexivity. }
  destruct (In_nth_error _ _ (find_direct_in _ _ _ Find)) as [i AtFn].
  destruct (emitted_listing _ _ _ _ Built AtFn Simple) as (plan & ctx & L & A & Listed).
  rewrite Lower in L. injection L as <-. rewrite Alloc in A. injection A as <-.
  assert (Y : In (Item i g pl rc Entry) (items md)).
  { apply item_origin. exists i,g,pl,rc. split; [exact AtFn|]. split; [exact Simple|]. split; [exact Lower|].
    split; [exact Alloc|now left]. }
  exists i. split; [exact Y|]. split; [exact Listed|]. split.
  - pose proof (public_target _ _ _ _ _ Listed Unique) as Target. now rewrite Sig,(context_name _ _ _ _ Lower Alloc),Name in Target.
  - eapply cut_member; [exact Y|now left].
Qed.
