(** The adapter calls the implementation named by the function object.
    We recover that label from the lowering plan and show that each
    parameter the body expects arrives in a register. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Steps Dominance.
From Backend Require Import Asm Plan Layout Regs Amd64ProcedureLoop Amd64Labels Amd64StaticUsesLines
  Amd64Survives Amd64AuditCompiler Amd64Compiled SelectLayout SelectDriver SelectWindows SelectRep
  SelectCallee SelectPacket SelectGenericWords SelectGenericLines SelectFunctionGet SelectPollStep.
Import ListNotations.
Local Open Scope nat_scope.

Lemma body_target os md n g tag need ws res pl rc :
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  find_direct n md = Some (Defined g) -> function_ok md n = true ->
  Abi.public_object g = Some (FastAndGeneric tag need ws res) ->
  Abi.lower_function (Abi.module_symbols md) g = Some pl -> allocated_context (Abi.module_symbols md) g pl = Some rc ->
  forallb (fun p => match fst p with W | L | P => true | _ => false end) (fn_params g) = true ->
  (match fn_ret g with RVoid | RClass (W | L | P) => true | _ => false end) = true ->
  Forall (fun p => In (fst p) [W;L;P]) (fn_params g) /\ In (fn_ret g) [RVoid;RClass W;RClass L;RClass P] /\
  (length (Abi.fast_params (fn_params g)) <= length bank -> forall i, ~ In (LocStack i) (inputs g)) /\
  exists i, let y := Item i g pl rc Entry in
    In y (items md) /\ listing os i g pl rc /\ label_pc (output_lines os) (impl_symbol tag (name_text n)) = Some (start os y) /\
    cuts os md (start os y) = true.
Proof.
  intros Built Unique Find Ok Object Lower Alloc Types Ret.
  unfold function_ok in Ok. rewrite Find in Ok. destruct (Abi.getter_target _ _); try discriminate.
  rewrite andb_true_iff,name_eqb_true,negb_true_iff in Ok. destruct Ok as [Name Simple].
  assert (Kinds : Forall (fun p => In (fst p) [W;L;P]) (fn_params g)).
  { rewrite forallb_forall in Types. apply Forall_forall. intros p At. specialize (Types p At). destruct (fst p); cbn; intuition discriminate. }
  split; [exact Kinds|]. split; [destruct (fn_ret g) as [[]| |ks|]; cbn; intuition discriminate|]. split.
  { intro Fits. destruct (short_bank _ Kinds 0%Z bank Fits) as [_ Bank].
    assert (Classes : forall i, map word_class (Abi.fast_params (fn_params g)) = map word_class (params i (fn_params g))).
    { clear -Kinds. induction Kinds as [|[k a] ps K Tail IH]; [reflexivity|].
      intros i. specialize (IH (i+1)%Z). unfold Abi.fast_params,params in *. destruct k; cbn; now rewrite IH. }
    unfold inputs,typed_locations. rewrite (Classes 0%Z). change (form_short_regs Registers) with (map fst bank).
    rewrite Bank. intros off Bad. apply in_map_iff in Bad as (r & Bad & _). discriminate. }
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
