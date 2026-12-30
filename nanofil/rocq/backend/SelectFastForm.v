(** A local pointer call can use the register convention when the
    signature in the function object matches the one in the call.
    We also compare the IR classes because two integer widths can
    have the same machine signature. *)

From Stdlib Require Import String List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Steps Sites Single Dominance.
From Backend Require Import Asm Plan Layout EmitInst Emit Fuse Regs Amd64ProcedureLoop Amd64Labels
  Amd64StaticUsesLines Amd64Survives Amd64AuditCompiler Amd64Compiled Located SelectLayout SelectDriver
  SelectWindows SelectAccessSource SelectDirect SelectInvoke SelectPacket SelectCallee SelectFastSource
  SelectFunctionGet SelectHomes SelectAuxSlot.
From Backend Require SelectResult SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition fast_op idx d p sig args size cells need results :=
  EPlain idx (PAbi [AOrigin; AReserveResult Registers;
    ADispatch (Tmp p) sig Registers (Abi.fast_args args) (SelectResult.result_slots d) size cells need results;
    AReleaseResult Registers]).

Definition decode op := match op with
  | EPlain idx (PAbi [AOrigin; AReserveResult Registers;
      ADispatch (Tmp p) sig Registers ws (ChSlots slots) size cells need results; AReleaseResult Registers]) =>
    if Z.eqb sig Abi.never_signature then None else
    let packet := fun d : SelectResult.destination => option_map (fun args => (idx,d,p,sig,args,size,cells,need,results)) (unpack ws) in
    match slots with
    | [] => packet (SelectResult.Plain None)
    | [KTmp d] => packet (SelectResult.Plain (Some d))
    | [KTmp d;KLower (KTmp e)] => if name_eqb d e then packet (SelectResult.Pair d) else None
    | _ => None end
  | _ => None end.

Lemma decode_spec op idx d p sig args size cells need results : decode op = Some (idx,d,p,sig,args,size,cells,need,results) ->
  op = fast_op idx d p sig args size cells need results /\ Z.eqb sig Abi.never_signature = false.
Proof.
  unfold decode. repeat match goal with
  | |- (if Z.eqb ?s Abi.never_signature then _ else _) = _ -> _ => destruct (Z.eqb s Abi.never_signature) eqn:Fast; [discriminate|]
  | |- (if name_eqb ?d ?e then _ else _) = _ -> _ => destruct (name_eqb d e) eqn:Eq; [apply name_eqb_true in Eq; subst e|discriminate]
  | |- option_map _ (unpack ?ws) = _ -> _ =>
      destruct (unpack ws) eqn:Same; [apply unpack_spec in Same; subst ws|discriminate]
  | |- match ?v with _ => _ end = _ -> _ => destruct v; cbn beta zeta; try discriminate end.
  all: injection 1; intros; subst; split; [reflexivity|assumption].
Qed.

Definition source_ok xs pm result p args := match xs with
  | Let q F CheckFunction [Tmp y] :: RawCall res (Tmp z) actual :: tail =>
    name_eqb y p && name_eqb z q && same_result res result && same_args actual args &&
    same_home (pm_home pm q) (HGhost q false) &&
    existsb (fun nk => name_eqb q (fst nk) && class_eqb F (snd nk)) (pm_temps pm) &&
    match tail with Loc _ _ :: _ => false | _ => true end
  | _ => false end.

Lemma source_spec xs pm result p args : source_ok xs pm result p args = true ->
  exists q rest, xs = Let q F CheckFunction [Tmp p] :: RawCall result (Tmp q) args :: rest /\
    pm_home pm q = HGhost q false /\ In (q,F) (pm_temps pm) /\ real_head rest.
Proof.
  unfold source_ok. destruct xs as [|i [|call rest]]; try discriminate.
  all: repeat match goal with | |- match ?v with _ => _ end = _ -> _ => destruct v; try discriminate end.
  rewrite !andb_true_iff,!name_eqb_true. intros [[[[[[-> ->] R] A] H] M] Head].
  apply same_result_eq in R. apply same_args_eq in A. subst.
  do 2 eexists. split; [reflexivity|]. split; [now apply same_home_eq|]. split.
  - apply existsb_exists in M as ([n k] & Member & Eq). rewrite andb_true_iff,name_eqb_true in Eq.
    destruct Eq as [-> K]. apply Interval.class_eqb_true in K. now rewrite K.
  - destruct rest as [|i rest]; [exact I|]. destruct i; exact I || discriminate.
Qed.

Definition callee_by (matches : list class -> list class -> bool) md n sig args result :=
  let sy := Abi.module_symbols md in
  function_ok md n && match find_direct n md with
  | Some (Defined g) => match Abi.public_object g,Abi.lower_function sy g with
    | Some (FastAndGeneric tag _ _ _),Some pl => match allocated_context sy g pl with
      | Some rc => no_local_objects g && Z.eqb tag sig && matches (map fst (fn_params g)) (map arg_class args) &&
          (same_return (fn_ret g) result || (same_return (fn_ret g) (RClass L) && same_return result (RClass W)) ||
           (same_return (fn_ret g) (RClass W) && same_return result (RClass L))) &&
          String.eqb (impl_symbol (pl_sig pl) (cx_name (rc_cx rc))) (impl_symbol sig (name_text n))
      | _ => false end
    | _,_ => false end
  | _ => false end.

Definition callee := callee_by same_classes.

Lemma copied_local md f p n sig args result :
  In (IFunc f) md -> copied_function f p = Some n -> callee md n sig args result = true -> Gimso.local_value md n.
Proof.
  intros Member Copy Test. unfold callee in Test. apply andb_true_iff in Test as [Ok _].
  destruct (once_position _ _ _ (copied_function_spec _ _ _ Copy)) as (s & Pos & _).
  destruct (dinst_site _ _ _ _ Pos) as (d & j & ->).
  destruct (position_inst _ _ _ _ _ Pos) as (b & k & B & _ & At & _).
  exact (local_copy md n f b p Ok Member B (nth_error_In _ _ At)).
Qed.

Lemma callee_spec matches os md ge n sig args result :
  ge_module ge = md -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  callee_by matches md n sig args result = true ->
  exists g pl rc i, let x := Item i g pl rc Entry in
    (Gimso.local_value md n -> SelectRuntime.local_fast md n g sig) /\
    fn_name g = n /\ find_fn ge n = Some (Defined g) /\ setjmp_func g = false /\ variadic_func g = false /\ local_objects g = [] /\
    Abi.lower_function (Abi.module_symbols md) g = Some pl /\ allocated_context (Abi.module_symbols md) g pl = Some rc /\
    matches (map fst (fn_params g)) (map arg_class args) = true /\ SelectResult.compatible_result (fn_ret g) result /\
    In x (items md) /\ listing os i g pl rc /\
    label_pc (output_lines os) (impl_symbol sig (name_text n)) = Some (start os x) /\ cuts os md (start os x) = true.
Proof.
  intros Env Built Unique Test. unfold callee_by in Test. apply andb_true_iff in Test as [Ok Test].
  unfold function_ok in Ok. destruct (find_direct n md) as [[g|]|] eqn:Find; try discriminate.
  destruct (Abi.getter_target _ _) in Ok; try discriminate.
  rewrite andb_true_iff,name_eqb_true,negb_true_iff in Ok. destruct Ok as [Name Simple].
  destruct (Abi.public_object g) as [[tag need ws res|]|] eqn:Object; try discriminate.
  destruct (Abi.lower_function _ _) as [pl|] eqn:Lower; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:Alloc; [|discriminate].
  rewrite !andb_true_iff,Z.eqb_eq,String.eqb_eq in Test. destruct Test as [[[[Empty ->] Params] Ret] Target].
  destruct (In_nth_error _ _ (find_direct_in _ _ _ Find)) as [i AtFn].
  destruct (emitted_listing _ _ _ _ Built AtFn Simple) as (plan & ctx & L & A & Listed).
  rewrite Lower in L. injection L as <-. rewrite Alloc in A. injection A as <-.
  exists g,pl,rc,i. intros x. split; [intro Local; split; [exact Local|split; [exact Find|now exists need,ws,res]]|].
  split; [exact Name|]. split; [unfold find_fn; now rewrite Env,Find|]. split; [exact Simple|]. split.
  { unfold Abi.public_object in Object. destruct (Abi.adapter_return _) in Object; [|discriminate].
    destruct (variadic_func g); [discriminate|reflexivity]. }
  split; [unfold no_local_objects in Empty; now destruct (local_objects g)|].
  split; [exact Lower|]. split; [exact Alloc|]. split; [exact Params|]. split.
  { rewrite !orb_true_iff,!andb_true_iff in Ret. destruct Ret as [[Eq|[Src Dst]]|[Src Dst]].
    - left. now apply same_return_eq.
    - right. left. split; now apply same_return_eq.
    - right. right. split; now apply same_return_eq. }
  assert (X : In x (items md)).
  { apply item_origin. exists i,g,pl,rc. split; [exact AtFn|]. split; [exact Simple|]. split; [exact Lower|].
    split; [exact Alloc|now left]. }
  split; [exact X|]. split; [exact Listed|]. split; [rewrite <- Target; now apply public_target|].
  apply (cut_member os md x); [exact X|now left].
Qed.
