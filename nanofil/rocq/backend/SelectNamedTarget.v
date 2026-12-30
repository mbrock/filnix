(** How do we know the processor will call the function we checked?
    We locate its address in the file and compare its parameters with
    the arguments the caller supplies. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Steps Dominance.
From Backend Require Import Asm Plan Layout Regs Emit EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Step Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler Amd64StaticUsesLines Amd64Survives
  Amd64EmitListing Amd64Labels Amd64LoopGuard SelectLayout SelectDriver SelectWindows SelectRep SelectRuntime
  SelectFunctionGet SelectInvoke SelectCallee SelectHomes SelectImport SelectTerms SelectNamedSpan
  SelectVariadicObject SelectVariadicDepth.
From Backend Require SelectPollStep Amd64WordFile SelectPacket SelectResult SelectSnapshotLayout SelectOutsideForm SelectLibrary.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition separate g := let ps := Abi.body_params g in
  forallb (fun p => negb (name_eqb va_snapshot (snd p))) (fn_params g) &&
  forallb (fun p => forallb (fun q => negb (name_eqb (snd p) (snd q)) ||
    negb (class_eqb (fst q) P) || class_eqb (fst p) P) ps) ps.

Lemma separate_spec g : separate g = true ->
  (forall xs, lookup va_snapshot (bindings g xs) = None) /\
  forall x k, In (k,x) (fn_params (private_body g)) -> In (P,x) (fn_params (private_body g)) -> k = P.
Proof.
  unfold separate. rewrite andb_true_iff,forallb_forall,forallb_forall. intros [Fresh Types]. split.
  - clear Types. unfold bindings. revert Fresh. generalize (fn_params g). intros ps Fresh xs.
    assert (Keep : forall e : env, lookup va_snapshot e = None ->
      lookup va_snapshot (fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine ps xs) e) = None).
    { revert xs. induction ps as [|p ps IH]; intros [|y ys] e Absent; try exact Absent.
      cbn [combine fold_left]. apply IH; [intros; apply Fresh; now right|].
      rewrite lookup_put_name. cbn [fst snd]. specialize (Fresh p (or_introl eq_refl)). apply negb_true_iff in Fresh. now rewrite Fresh. }
    now apply Keep.
  - intros x k A B. specialize (Types (k,x) A). apply forallb_forall with (x:=(P,x)) in Types; [|exact B].
    cbn [fst snd] in Types. rewrite Walk.name_eqb_refl in Types. now destruct k.
Qed.

(** The thunk saves each double as a long. The fixed parameters must
    agree with both descriptions, so only the variadic tail can carry
    doubles. The callee reads those bits from its [[snapshot]]. *)
Definition arguments ps args :=
  forallb (fun arg => match arg with Arg (W | L | P | Double) _ => true | _ => false end) args &&
  same_classes ps (firstn (List.length ps) (map SelectPacket.arg_class args)) &&
  same_classes ps (firstn (List.length ps) (map SelectPacket.arg_class (SelectLibrary.buffer_args args))).

Definition accepts md n sig args caller d := let sy := Abi.module_symbols md in
  match find_direct n md with
  | Some (Semantics.Defined g) =>
    let count := List.length (fn_params g) in let k := List.length (Abi.fast_params (fn_params g)) in
    variadic_func g && Nat.leb count (List.length args) && Nat.leb (List.length args) 32 &&
    (0 <? sig) && (sig <? size_modulus S64) && function_ok md n && separate g &&
    arguments (map fst (fn_params g)) args &&
    same_return (fn_ret g) (SelectResult.result_type caller d) &&
    match fn_ret g with RVoid | RClass (W | L | P) => true | _ => false end &&
    match Abi.lower_function sy g with
    | Some pl => match allocated_context sy g pl,pl_object pl with
      | Some rc,GenericOnly _ _ res =>
        (promotion_depth args + SelectSnapshotLayout.pop k + 16 + Z.max 0 (SelectRep.depth rc) <=? stack_slack) &&
        variadic_thunk md (ins0 "call" [sym (SelectOutsideForm.target n sig)]) &&
        match force_pieces (module_code_allocated md) with
        | Some os => spans os md n sig args caller d res
        | None => false end
      | _,_ => false end
    | None => false end
  | _ => false end.

Lemma accepted md os n sig args caller d : let sy := Abi.module_symbols md in
  force_pieces (module_code_allocated md) = Some os -> accepts md n sig args caller d = true ->
  exists g pl rc need ws res, let count := List.length (fn_params g) in let k := List.length (Abi.fast_params (fn_params g)) in
    find_direct n md = Some (Semantics.Defined g) /\ variadic_func g = true /\
    (count <= List.length args)%nat /\ (List.length args <= 32)%nat /\ (k <= 64)%nat /\
    0 < sig < size_modulus S64 /\ function_ok md n = true /\ separate g = true /\
    forallb (fun arg => match arg with Arg (W | L | P | Double) _ => true | _ => false end) args = true /\
    map fst (fn_params g) = firstn count (map SelectPacket.arg_class (SelectLibrary.buffer_args args)) /\
    fn_ret g = SelectResult.result_type caller d /\ In (fn_ret g) [RVoid;RClass W;RClass L;RClass P] /\
    Abi.lower_function sy g = Some pl /\ allocated_context sy g pl = Some rc /\
    pl_object pl = GenericOnly need ws res /\ Abi.public_object g = Some (GenericOnly need ws res) /\
    0 <= need <= 8 * Z.of_nat (List.length args) /\
    promotion_depth args + SelectSnapshotLayout.pop k + 16 + Z.max 0 (SelectRep.depth rc) <= stack_slack /\
    variadic_thunk md (ins0 "call" [sym (SelectOutsideForm.target n sig)]) = true /\ spans os md n sig args caller d res = true.
Proof.
  intros sy Built. unfold accepts. destruct (find_direct _ _) as [[g|]|]; try discriminate.
  destruct (Abi.lower_function _ _) as [pl|] eqn:Lower; [|intros [_ Bad]%andb_true_iff; discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:Ctx; [|intros [_ Bad]%andb_true_iff; discriminate].
  destruct (pl_object pl) as [|need ws res] eqn:Kind; [intros [_ Bad]%andb_true_iff; discriminate|].
  rewrite Built,!andb_true_iff,!Nat.leb_le,!Z.ltb_lt,Z.leb_le.
  intros [[[[[[[[[[Var Fixed] Count] Low] High] Ok] Sep] Params] Ret] Types] [[Room Cut] Lines]].
  assert (Width : (List.length (Abi.fast_params (fn_params g)) <= 64)%nat).
  { enough (forall ps, (List.length (Abi.fast_params ps) <= 2 * List.length ps)%nat) by
      (specialize (H (fn_params g)); lia).
    unfold Abi.fast_params. induction ps as [|[k id] ps IH]; [easy|]. destruct k; cbn; lia. }
  unfold arguments in Params. rewrite !andb_true_iff,length_map in Params.
  destruct Params as [[Classes _] Params]. apply same_classes_eq in Params. apply same_return_eq in Ret.
  assert (Result : In (fn_ret g) [RVoid;RClass W;RClass L;RClass P]) by (destruct (fn_ret g) as [[]| |ks|]; cbn; intuition discriminate).
  pose proof (proj2 (Amd64WordFile.lowered_public _ _ _ Lower)) as Obj.
  replace (pl_object (entry_plan g pl)) with (pl_object pl) in Obj by (unfold entry_plan,share_param_lowers; destruct (shared_flights g); reflexivity).
  rewrite Kind in Obj. assert (Enough : 0 <= need <= 8 * Z.of_nat (List.length args)).
  { unfold Abi.public_object in Obj. destruct (Abi.adapter_return _); [|discriminate]. rewrite Var in Obj.
    injection Obj as <- _ _. rewrite Zlength_correct,length_map.
    change (0 <= 8 * Z.of_nat (List.length (fn_params g)) <= 8 * Z.of_nat (List.length args)). lia. }
  destruct Enough. exists g,pl,rc,need,ws,res. repeat split; try assumption; reflexivity.
Qed.

Lemma target os md {rt} (a : addresses rt (output_lines os)) w n g pl rc need ws res :
  let sy := Abi.module_symbols md in let generic := impl_symbol 0 (name_text n) in
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  find_direct n md = Some (Semantics.Defined g) -> function_ok md n = true ->
  (exists body, linked_word rt (generic ++ ".body") 0 = Some body /\
    forall v m, represents_memory w v m -> accessible S64 body v = true /\
      forall plan pc, Abi.lower_function sy g = Some plan ->
        label_pc (output_lines os) (impl_symbol (pl_sig plan) (name_text n)) = Some pc -> word_at v body = address_of a pc) ->
  Abi.lower_function sy g = Some pl -> allocated_context sy g pl = Some rc -> pl_object pl = GenericOnly need ws res ->
  exists i body, let y := Item i g pl rc Entry in
    In y (items md) /\ listing os i g pl rc /\ linked_word rt (generic ++ ".body") 0 = Some body /\
    body_read rt (output_lines os) body 8 Read /\
    (forall v m, represents_memory w v m -> accessible S64 body v = true /\ word_at v body = address_of a (start os y)) /\
    (start os y < List.length (output_lines os))%nat.
Proof.
  intros sy generic Built Unique Find Ok (body & Link & Read) Lower Ctx Kind.
  unfold function_ok in Ok. rewrite Find in Ok. destruct (Abi.getter_target _ _); try discriminate.
  rewrite andb_true_iff,name_eqb_true,negb_true_iff in Ok. destruct Ok as [Name Plain].
  destruct (In_nth_error _ _ (find_direct_in _ _ _ Find)) as [i At].
  destruct (emitted_listing _ _ _ _ Built At Plain) as (p & r & Plan & Alloc & Listed).
  unfold sy in Lower,Ctx. rewrite Lower in Plan. injection Plan as <-. rewrite Ctx in Alloc. injection Alloc as <-.
  set (y := Item i g pl rc Entry). assert (Y : In y (items md)).
  { apply item_origin. exists i,g,pl,rc. split; [exact At|]. split; [exact Plain|]. split; [exact Lower|]. split; [exact Ctx|now left]. }
  pose proof (SelectPollStep.context_name _ _ _ _ Lower Ctx) as Label. rewrite Name in Label.
  exists i,body. split; [exact Y|]. split; [exact Listed|]. split; [exact Link|]. split.
  - apply (body_permission os md y rt body need ws res Built Y Kind).
    cbn [y context]. now rewrite Label.
  - split.
    + intros v m Hist. destruct (Read v m Hist) as [Access Word]. split; [exact Access|].
      apply (Word pl _ Lower). rewrite <- Label. now apply public_target.
    + destruct Listed as [suffix File]. unfold head,allocated_head in File. rewrite File.
      cbn [start index fn lowered context action]. rewrite !length_app. unfold rentry_lines. cbn [app List.length]. lia.
Qed.
