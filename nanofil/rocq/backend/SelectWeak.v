(** A [[getter]] can have a label in this file even when the caller
    uses the procedure linkage table. The file machine assumes that
    the loader kept that label. The IR must give the copied pointer
    the same address and [[capability]] as the getter. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Flow Amd64Machine Amd64File
  Amd64ProcedureLoop Amd64AuditCompiler Amd64Compiled Amd64LoopGuard Gimso SelectDriver
  SelectRuntime SelectCold SelectFunctionGet SelectGetter SelectImportSegment.
From Backend Require Abi EmitData SelectOutsideForm.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Definition ordinary_target md n := find_alias n md = None /\
  ((exists g, find_direct n md = Some (Semantics.Defined g)) \/
   exists lk al items linkage flags, In (IData n lk al items) md /\
     EmitData.linkage_flags lk = Some (linkage,flags)).

Definition function_value w md ge n := forall g, find_direct n md = Some (Semantics.Defined g) ->
  exists b, function_lower w n = Some b /\ lookup n (ge_globals ge) = Some (mkPtr b (Fn n)).

(** An alias returns its target's pointer. The alias itself needs no
    function object. The link supplies the target's address even if
    no instruction copies the target by its own name. *)
Definition weak_links w md ge :=
  (forall n, Abi.weak_defined (Abi.module_symbols md) n = true -> copies_global md n -> function_value w md ge n) /\
  (forall n target, find_alias n md = Some target -> copies_global md n -> ordinary_target md target ->
    function_value w md ge target /\ lookup n (ge_globals ge) = lookup target (ge_globals ge)) /\
  (** A file may pass an imported function's address without calling it.
      The IR must then give that name the pointer the getter returns. *)
  (forall n b, Gimso.value_only_import md n -> function_lower w n = Some b ->
    lookup n (ge_globals ge) = Some (mkPtr b (Fn n))).

Definition object_ok md n := getter_ok md n || defined_here md n.

Definition alias_body md target :=
  let op := if EmitData.alias_target_local (Abi.module_symbols md) target then sym else plt in
  [ins "push" "q" [reg "rax"]; ins0 "call" [op (getter_symbol (name_text target))];
   ins "pop" "q" [reg "rcx"]; ins0 "ret" []].

Definition weak_ok md n := match find_alias n md with
  | None => Abi.weak_defined (Abi.module_symbols md) n && object_ok md n
  | Some target =>
    existsb (fun it => match it with IAlias x (TAtom "weak") y => name_eqb n x && name_eqb target y
                                   | _ => false end) md &&
    match find_alias target md,force_pieces (module_code_allocated md) with
    | None,Some os => object_ok md target &&
      match label_pc (output_lines os) (getter_symbol (name_text n)) with
      | Some pc => SelectOutsideForm.span os md pc (alias_body md target)
      | None => false end
    | _,_ => false end
  end.

Definition object_value w md ge n := getter_ok md n = true \/
  (defined_here md n = true /\ exists b, function_lower w n = Some b /\ lookup n (ge_globals ge) = Some (mkPtr b (Fn n))).

Lemma object_spec w md ge n : object_ok md n = true -> function_value w md ge n -> object_value w md ge n.
Proof.
  unfold object_ok. rewrite orb_true_iff. intros [Data|Fn] Value; [now left|]. right. split; [exact Fn|].
  unfold defined_here in Fn. destruct (find_direct _ _) as [[g|]|] eqn:Find; try discriminate. now apply (Value g).
Qed.

Lemma weak_spec w md os ge n : force_pieces (module_code_allocated md) = Some os ->
  weak_links w md ge -> copies_global md n -> weak_ok md n = true ->
  object_value w md ge n \/ exists target dst,
    label_pc (output_lines os) (getter_symbol (name_text n)) = Some dst /\
    straight md os dst (alias_body md target) /\
    lookup n (ge_globals ge) = lookup target (ge_globals ge) /\ object_value w md ge target.
Proof.
  intros Built [Direct [Alias _]] Copy. unfold weak_ok. destruct (find_alias n md) as [target|] eqn:Find.
  2: { rewrite andb_true_iff. intros [Weak Obj]. left. exact (object_spec _ _ _ _ Obj (Direct _ Weak Copy)). }
  rewrite Built,andb_true_iff. intros [_ Test]. destruct (find_alias target md) eqn:End; [discriminate|].
  apply andb_true_iff in Test as [Obj Span]. destruct (label_pc _ _) as [dst|] eqn:Label; [|discriminate].
  assert (Good : ordinary_target md target).
  { split; [exact End|]. apply orb_true_iff in Obj as [Data|Fn].
    - destruct (checked_getter _ _ Data) as (lk & al & items & link & flags & Member & Flags & _).
      right. exists lk,al,items,link,flags. now split.
    - unfold defined_here in Fn. destruct (find_direct _ _) as [[g|]|]; try discriminate. left. now exists g. }
  destruct (Alias _ _ Find Copy Good) as [Value Same]. right. exists target,dst.
  split; [reflexivity|]. split; [now apply SelectOutsideForm.span_spec|]. split; [exact Same|now apply object_spec].
Qed.
