(** Taking a function's address reads its name from the IR environment.
    The compiled [[getter]] instead adds sixteen to a linker symbol.
    Both must produce the same address and the same [[capability]]. *)

From Stdlib Require Import String List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Steps.
From Backend Require Import Asm Plan Layout Regs Emit EmitObject Amd64Word Amd64Flow
  Amd64ProcedureLoop Amd64Compiled Amd64AuditCompiler Amd64StaticUsesLines Amd64Survives
  Amd64EmitListing Amd64Labels Amd64LoopGuard SelectLayout SelectDriver SelectWindows SelectReport
  Gimso SelectRuntime SelectFootprint.
From Backend Require SelectPollStep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition function_ok md n :=
  match Abi.getter_target (Abi.module_symbols md) n, find_direct n md with
  | GetLocal _, Some (Defined g) => name_eqb (fn_name g) n && negb (setjmp_func g)
  | _, _ => false end.

Lemma local_copy md n f b d : function_ok md n = true -> In (IFunc f) md ->
  In b (fn_blocks f) -> In (Let d P Copy [Global n]) (b_insts b) -> local_value md n.
Proof.
  intros Test F B I. split; [now exists f,b,d|]. unfold function_ok, Abi.getter_target in Test |- *.
  destruct (_ && _); [|destruct (nm_mem _ _); discriminate].
  destruct (find_direct n md) as [[g|]|]; try discriminate. split; [reflexivity|now exists g].
Qed.

(** Readiness supplies a table row for the copied name. The runtime's
    [linked_functions] clause then places the symbol sixteen bytes below
    that row's lower bound, so the IR lookup recovers the bound itself. *)
Lemma function_address md rt ge w c n v m : environment_of md rt ge -> honest w rt ->
  SelectRuntime.ready w md c -> local_value md n -> represents_memory w v m ->
  exists b g, function_lower w n = Some b /\ function_header v b /\
    symbol_address rt (function_object_symbol (name_text n)) = Some (b-16) /\
    lookup n (ge_globals ge) = Some (mkPtr b (Fn n)) /\ find_fn ge n = Some (Defined g) /\
    function_check_res ge (mkPtr b (Fn n)) = Some ok.
Proof.
  intros Env H Ready Local Hist. destruct (initial_functions _ _ _ Ready n Local) as [b Row].
  destruct (linked_functions _ _ H n b Row) as [Symbol Header].
  pose proof (linked_function_value _ _ _ Env _ _ Local Symbol) as Lookup. rewrite Z.sub_add in Lookup.
  destruct Local as (_ & _ & g & Find). exists b,g. split; [exact Row|]. split; [now apply (Header v m)|].
  split; [exact Symbol|]. split; [exact Lookup|]. split.
  - unfold find_fn. now rewrite (proj1 (environment_base _ _ _ Env)), Find.
  - unfold function_check_res. cbn [ptr_cap]. rewrite (visible_function _ _ _ Lookup eq_refl). cbn [ptr_addr]. now rewrite Z.eqb_refl.
Qed.

Definition getter_lines n := [ins "lea" "q" [ORip (payload_of (function_object_symbol (name_text n))); reg "rax"];
  ins "mov" "q" [reg "rax"; reg "rdx"]; ins0 "ret" []].

(** A weak function emits the same getter as a strong one. Its caller
    uses the procedure linkage table even when this file defines it. *)
Definition defined_here md n := match find_direct n md with
  | Some (Defined g) => name_eqb (fn_name g) n && negb (setjmp_func g)
  | _ => false end.

Lemma local_definition md n : function_ok md n = true -> defined_here md n = true.
Proof. unfold function_ok,defined_here. now destruct (Abi.getter_target _ _). Qed.

(** The getter follows the last block. Neither an instruction nor a
    return from a call in that block can resume inside the getter. *)
Lemma function_position os md n : force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> defined_here md n = true ->
  exists dst, label_pc (output_lines os) (getter_symbol (name_text n)) = Some dst /\
    placed_at (output_lines os) dst (getter_lines n) /\
    forall j, (dst <= j < dst + 3)%nat -> cuts os md j = false.
Proof.
  intros Built Unique Test. unfold defined_here in Test.
  destruct (find_direct n md) as [[f|]|] eqn:Find; try discriminate.
  apply andb_true_iff in Test as [Name Plain]. apply negb_true_iff in Plain. apply term_eqb_eq in Name.
  destruct (In_nth_error _ _ (find_direct_in _ _ _ Find)) as [i At].
  destruct (emitted_listing _ _ _ _ Built At Plain) as (pl & rc & Plan & Ctx & _).
  set (x := Item i f pl rc Entry). assert (X : In x (items md)).
  { apply item_origin. exists i,f,pl,rc. split; [exact At|]. split; [exact Plain|].
    split; [exact Plan|]. split; [exact Ctx|now left]. }
  set (prefix := head os i f pl rc ++ reblocks_lines_acc rc (allocated_blocks pl) []).
  destruct (proj1 (tail_listing os md x Built X)) as [post File].
  change (output_lines os = prefix ++ allocated_tail f pl rc ++ post) in File.
  assert (Split : exists pre rest, allocated_tail f pl rc = pre ++ label (getter_symbol (name_text n)) :: getter_lines n ++ rest).
  { unfold allocated_tail,function_object_lines. cbn zeta. rewrite (SelectPollStep.context_name _ _ _ _ Plan Ctx),Name.
    destruct (pl_object _); unfold function_object,variadic_object; cbn zeta; rewrite <- !app_assoc.
    all: match goal with |- exists _ _, (?a ++ ?b ++ ?d ++ ?e ++ ?j ++ ?k ++ ?q ++ object_getter _ _ ++ ?t) = _ =>
      exists (a ++ b ++ d ++ e ++ j ++ k ++ q ++ [Dir (DType (LSym (getter_symbol (name_text n))) (LSym "function"))]),t;
        now rewrite <- !app_assoc end. }
  destruct Split as (pre & rest & Split). set (before := prefix ++ pre).
  rewrite Split, <- !app_assoc, (app_assoc prefix pre) in File. fold before in File.
  exists (S (List.length before)). split; [exact (label_pc_at _ _ _ _ Unique File)|]. split.
  - pose proof (placed_in_piece (before ++ [label (getter_symbol (name_text n))]) (getter_lines n) (rest ++ post)) as Here.
    rewrite length_app, <- app_assoc, Nat.add_1_r in Here. rewrite File. exact Here.
  - intros j Range. apply (tail_interior os md x Built X).
    change (List.length prefix < j < List.length prefix + List.length (allocated_tail f pl rc))%nat.
    unfold before in Range. rewrite Split, length_app. rewrite length_app in Range. cbn [getter_lines app List.length]. lia.
Qed.
