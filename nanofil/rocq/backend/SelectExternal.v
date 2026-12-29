(** A call through the procedure linkage table still looks for a
    label in the current file first. We show that the emitter keeps
    every definition outside the runtime's namespace. *)

From Stdlib Require Import List String Ascii Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Fuse Layout EmitOps EmitInst EmitObject
  EmitThunk Emit EmitData Regs Amd64Labels Amd64EmitSymbols Amd64EmitDataLabels
  Amd64EmitListing Amd64StaticUsesLines Amd64Compiled Amd64AuditCompiler
  Amd64Flow Amd64ProcedureLoop Amd64Survives SelectNames.
From Backend Require Gimso.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** Runtime names start with f or an underscore. The stronger test on
    the first character also covers helpers added under either prefix. *)
Definition runtime_name (s : string) :=
  match s with String c _ => Ascii.eqb c "f" || Ascii.eqb c "_" | _ => false end.

Local Definition apart (s : string) := runtime_name s = false /\ s <> EmptyString.
Local Definition safe_line l := match l with Label (LSym s) => apart s | _ => True end.
Local Definition clean := Forall safe_line.

Local Lemma suffix s t : apart s -> apart (s ++ t)%string.
Proof. destruct s; intros [H N]; [contradiction|split; [exact H|discriminate]]. Qed.

Local Lemma joined xs ys : clean xs -> clean ys -> clean (xs ++ ys).
Proof. intros X Y. now apply Forall_app. Qed.

Local Lemma backwards xs ys : clean xs -> clean ys -> clean (rev_append xs ys).
Proof. intros X Y. rewrite rev_append_rev. apply joined; [now apply Forall_rev|exact Y]. Qed.

Local Lemma fragments {A} (f : A -> list line) xs :
  (forall x, clean (f x)) -> clean (flat_map f xs).
Proof. intro H. induction xs; [constructor|apply joined; auto]. Qed.

Local Ltac emitter xs := lazymatch xs with ?f _ => emitter f | _ => xs end.
Local Ltac fragment rules :=
  lazymatch goal with
  | |- clean [] => apply Forall_nil
  | |- clean (_ :: _) => apply Forall_cons
  | |- Forall safe_line ?xs => change (clean xs)
  | |- clean (_ ++ _) => apply joined
  | |- clean (rev_append _ _) => apply backwards
  | |- clean (rev' _) => unfold rev' at 1
  | |- clean (flat_map _ _) => apply fragments; intro
  | |- clean (map _ _) => apply Forall_map; apply Forall_forall; intros
  | |- safe_line (label ?s) => change (apart s)
  | |- safe_line (fixed_line ?m) => destruct m; exact I
  | |- safe_line _ => exact I
  | |- apart ?s => first [split; [reflexivity|discriminate] | assumption | apply suffix]
  | |- clean (match ?x with _ => _ end) => destruct x
  | |- clean ?xs => first [rules | match goal with IH : _ |- _ => simple apply IH end |
      let f := emitter xs in unfold f at 1]
  end.

Local Ltac scan rules := repeat (cbn beta iota zeta; fragment rules).
Local Ltac listing := scan ltac:(fail).

Local Lemma adapter ts ls g : apart g -> clean (adapter_stack ts ls g).
Proof. revert ls. induction ts; intros; cbn [adapter_stack]; listing. Qed.
Local Lemma registers ts ls g : apart g -> clean (adapter_registers ts ls g).
Proof. revert ls. induction ts; intros; cbn [adapter_registers]; listing. Qed.
Local Lemma stores os rs : clean (generic_reg_stores os rs).
Proof. revert rs. induction os; intros; cbn [generic_reg_stores]; listing. Qed.
Local Lemma copies os i : clean (generic_buffer_copies os i).
Proof. revert i. induction os; intros; cbn [generic_buffer_copies]; listing. Qed.
Local Lemma integers rs os : clean (generic_typed_gprs rs os).
Proof. revert os. induction rs; intros; cbn [generic_typed_gprs]; listing. Qed.
Local Lemma floats rs os : clean (generic_typed_xmms rs os).
Proof. revert os. induction rs; intros; cbn [generic_typed_xmms]; listing. Qed.
Local Lemma objects cx p impl : clean (function_object_lines cx p impl).
Proof.
  scan ltac:(first [simple apply adapter | simple apply registers | simple apply stores |
    simple apply copies | simple apply integers | simple apply floats]).
Qed.

Local Lemma mixed ws ls ss : clean (save_mixed_words ws ls ss).
Proof. revert ls ss. induction ws; intros; cbn [save_mixed_words]; listing. Qed.
Local Lemma typed rs os : clean (thunk_typed_loads rs os).
Proof. revert os. induction rs; intros; cbn [thunk_typed_loads]; listing. Qed.
Local Lemma loads os rs : clean (thunk_reg_loads os rs).
Proof. revert rs. induction os; intros; cbn [thunk_reg_loads]; listing. Qed.
Local Lemma buffer os i : clean (thunk_buffer_copies os i).
Proof. revert i. induction os; intros; cbn [thunk_buffer_copies]; listing. Qed.
Local Lemma thunks t : clean (thunk_lines t).
Proof.
  destruct (th_sig t) eqn:Sig; unfold thunk_lines; rewrite Sig; scan ltac:(first [simple apply mixed | simple apply typed |
    simple apply loads | simple apply buffer | simple apply adapter | simple apply registers]).
Qed.

(** A function that calls setjmp keeps its stack implementation.
    Both implementations use the same loads and stores in many cases. *)
Local Lemma read_slot cx v k r : clean (load cx v k r).
Proof. listing. Qed.
Local Lemma read_reg rc v k r : clean (rload rc v k r).
Proof. scan ltac:(simple apply read_slot). Qed.
Local Lemma write_reg rc r k : clean (rstore_key rc r k).
Proof. listing. Qed.
Local Lemma read_into rc v h d e : clean (rload_into rc v h d e).
Proof. listing. Qed.
Local Ltac operands := first [simple apply read_slot | simple apply read_reg |
  simple apply write_reg | simple apply read_into].
Local Lemma word_read cx s r : clean (word_reg_load cx s r).
Proof. scan operands. Qed.
Local Lemma word_reg rc s r : clean (rword_reg_load rc s r).
Proof. scan operands. Qed.
Local Ltac words := first [operands | simple apply word_read | simple apply word_reg].

Local Lemma stack_args cx ws ls : clean (typed_stack_args cx ws ls).
Proof. revert ls. induction ws; intros; cbn [typed_stack_args]; scan words. Qed.
Local Lemma reg_args cx ws ls : clean (typed_register_args cx ws ls).
Proof. revert ls. induction ws; intros; cbn [typed_register_args]; scan words. Qed.
Local Lemma store_regs cx ks rs : clean (reg_slot_stores cx ks rs).
Proof. revert rs. induction ks; intros; cbn [reg_slot_stores]; listing. Qed.
Local Lemma store_buffer cx ks i : clean (buffer_slot_copies cx ks i).
Proof. revert i. induction ks; intros; cbn [buffer_slot_copies]; listing. Qed.
Local Lemma result_regs cx ts rs : clean (typed_result_gprs cx ts rs).
Proof. revert rs. induction ts; intros; cbn [typed_result_gprs]; listing. Qed.
Local Lemma result_xmm cx ts rs : clean (typed_result_xmms cx ts rs).
Proof. revert rs. induction ts; intros; cbn [typed_result_xmms]; listing. Qed.
Local Lemma zeros n i : clean (zero_words n i).
Proof. revert i. induction n; intros; cbn [zero_words]; listing. Qed.
Local Lemma payload cx save ks i : clean (setjmp_payload_copy cx save ks i).
Proof. revert i. induction ks; intros; cbn [setjmp_payload_copy]; listing. Qed.
Local Lemma actions cx b i a : clean (action_lines cx b i a).
Proof.
  scan ltac:(first [words | simple apply stack_args | simple apply reg_args | simple apply store_regs |
    simple apply store_buffer | simple apply result_regs | simple apply result_xmm | simple apply zeros |
    simple apply payload]).
Qed.
Local Lemma compute cx b i d k o args : clean (let_lines cx b i d k o args).
Proof. scan words. Qed.
Local Lemma stack_access cx b i a : clean (raw_access cx b i a).
Proof. scan words. Qed.
Local Lemma stack_inst cx b i pi : clean (inst_lines cx b i pi).
Proof. scan ltac:(first [words | simple apply actions | simple apply compute | simple apply stack_access]). Qed.
Local Lemma stack_body cx b i xs : clean (insts_lines cx b i xs).
Proof. revert i. induction xs; intros; cbn [insts_lines]; scan ltac:(simple apply stack_inst). Qed.
Local Lemma lower n i base : clean (lower_entry_stores n i base).
Proof. revert i. induction n; intros; cbn [lower_entry_stores]; listing. Qed.
Local Lemma incoming cx ws ls : clean (typed_incoming cx ws ls).
Proof. revert ls. induction ws; intros; cbn [typed_incoming]; scan words. Qed.
Local Lemma returns cx ws rs : clean (typed_return_loads cx ws rs).
Proof. revert rs. induction ws; intros; cbn [typed_return_loads]; scan words. Qed.
Local Lemma results cx ws off : clean (buffer_words cx ws off).
Proof. revert off. induction ws; intros; cbn [buffer_words]; scan words. Qed.
Local Lemma stack_function p : clean (function_code false p).
Proof.
  scan ltac:(first [words | simple apply stack_body | simple apply lower | simple apply incoming |
    simple apply returns | simple apply results | simple apply objects]).
Qed.

(** The allocator emits groups of moves in reverse order. Reversing
    a group changes neither its labels nor the prefixes they carry. *)
Local Lemma moves n ms acc : clean acc -> clean (compile_pmoves_fuel n ms acc).
Proof. revert ms acc. induction n; intros; cbn [compile_pmoves_fuel]; listing. Qed.
Local Lemma shim ws ls acc : clean acc -> clean (private_shim_acc ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [private_shim_acc]; listing. Qed.
Local Lemma private_in rc p ws ls acc : clean acc -> clean (rtyped_incoming_acc rc p ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [rtyped_incoming_acc]; scan words. Qed.
Local Lemma public_in rc ws ls acc : clean acc -> clean (rpublic_incoming_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [rpublic_incoming_acc]; scan words. Qed.
Local Lemma lowers n i base skip : clean (rlower_entry_stores n i base skip).
Proof. revert i. induction n; intros; cbn [rlower_entry_stores]; listing. Qed.
Local Lemma clear_lowers n base skip : clean (rlowers_zeroing n base skip).
Proof.
  unfold rlowers_zeroing. pose proof (lowers (Z.to_nat n) 0%Z base skip) as H.
  destruct (rlower_entry_stores _ _ _ _); [constructor|constructor; [exact I|exact H]].
Qed.
Local Lemma head_lines f pl rc : clean (allocated_head f pl rc).
Proof. scan ltac:(first [words | simple apply shim | simple apply private_in | simple apply public_in | simple apply clear_lowers]). Qed.
Local Lemma tail_lines f pl rc : clean (allocated_tail f pl rc).
Proof. scan ltac:(first [words | simple apply objects]). Qed.

Local Lemma stack_in rc ws ls acc : clean acc -> clean (rtyped_stack_args_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [rtyped_stack_args_acc]; scan words. Qed.
Local Lemma reg_in rc ws ls acc : clean acc -> clean (rtyped_register_args_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [rtyped_register_args_acc]; scan words. Qed.
Local Lemma private_stack rc ws ls acc : clean acc -> clean (rprivate_stack_args_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [rprivate_stack_args_acc]; scan words. Qed.
Local Lemma private_regs rc ws ls acc : clean acc -> clean (rprivate_reg_args_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros; cbn [rprivate_reg_args_acc]; scan words. Qed.
Local Lemma reg_out rc ks rs acc : clean acc -> clean (rreg_slot_stores_acc rc ks rs acc).
Proof. revert rs acc. induction ks; intros; cbn [rreg_slot_stores_acc]; scan words. Qed.
Local Lemma buffer_out rc ks i acc : clean acc -> clean (rbuffer_slot_copies_acc rc ks i acc).
Proof. revert i acc. induction ks; intros; cbn [rbuffer_slot_copies_acc]; scan words. Qed.
Local Lemma integer_out rc ts rs acc : clean acc -> clean (rtyped_result_gprs_acc rc ts rs acc).
Proof. revert rs acc. induction ts; intros; cbn [rtyped_result_gprs_acc]; scan words. Qed.
Local Lemma float_out rc ts rs acc : clean acc -> clean (rtyped_result_xmms_acc rc ts rs acc).
Proof. revert rs acc. induction ts; intros; cbn [rtyped_result_xmms_acc]; scan words. Qed.
Local Lemma allocated_actions rc b i a : clean (raction_lines rc b i a).
Proof.
  scan ltac:(first [words | simple apply stack_in | simple apply reg_in | simple apply private_stack |
    simple apply private_regs | simple apply reg_out | simple apply buffer_out | simple apply integer_out |
    simple apply float_out | simple apply actions | simple apply zeros]).
Qed.
Local Lemma arithmetic rc b i d k o args : clean (rlet_lines rc b i d k o args).
Proof. scan ltac:(first [words | simple apply compute]). Qed.
Local Lemma access rc b i a : clean (rraw_access rc b i a).
Proof. scan words. Qed.
Local Lemma instruction rc b ei : clean (reinst_lines rc b ei).
Proof. scan ltac:(first [words | simple apply arithmetic | simple apply access | simple apply allocated_actions]). Qed.
Local Lemma return_regs rc ws rs acc : clean acc -> clean (rtyped_return_loads_acc rc ws rs acc).
Proof. revert rs acc. induction ws; intros; cbn [rtyped_return_loads_acc]; scan words. Qed.
Local Lemma return_buffer rc ws i acc : clean acc -> clean (rbuffer_words_acc rc ws i acc).
Proof. revert i acc. induction ws; intros; cbn [rbuffer_words_acc]; scan words. Qed.
Local Lemma jump rc b next j : clean (rejump_lines rc b next j).
Proof. scan ltac:(first [words | simple apply return_regs | simple apply return_buffer | simple apply moves]). Qed.

(** ## Resolving runtime calls

    Only symbolic labels participate in lookup. A weak declaration
    names a symbol in a directive, and an alias defines a getter with
    a prefix. Neither defines the source name as a label. *)

Local Lemma symbols_apart ls : clean ls -> labels_obey apart ls.
Proof.
  intro H. induction H as [|l ls H Rest IH]; [constructor|].
  destruct l as [[|s]| | |]; try exact IH. constructor; assumption.
Qed.

Local Lemma collected {A} (f : A -> list string) xs :
  (forall x, Forall apart (f x)) -> Forall apart (flat_map f xs).
Proof. intro H. induction xs; [constructor|apply Forall_app; auto]. Qed.

Local Lemma blocks rc bs : Forall apart (block_names rc bs).
Proof.
  induction bs as [|b bs IH]; [constructor|]. cbn [block_names].
  constructor; [split; [reflexivity|discriminate]|]. rewrite !Forall_app.
  split; [apply collected; intro i; apply symbols_apart, instruction|].
  split; [apply symbols_apart, jump|exact IH].
Qed.

Local Lemma data_name n s : defines n s -> apart s.
Proof.
  intros H. destruct H as [s H| | |]; [destruct H| | |].
  all: split; [reflexivity|discriminate].
Qed.

Local Lemma item_labels sy it : Forall apart (item_names sy it).
Proof.
  destruct it as [f| |n lk a xs|n lk t]; cbn [item_names].
  - destruct (lower_function sy f) as [pl|]; [|constructor].
    destruct (setjmp_func f); [apply symbols_apart, stack_function|].
    destruct (allocated_context sy f pl); [|constructor]. rewrite !Forall_app.
    split; [apply symbols_apart, head_lines|]. split; [apply blocks|apply symbols_apart, tail_lines].
  - constructor.
  - exact (labels_weaken _ _ _ (data_name _) (data_labels n lk a xs)).
  - exact (labels_weaken _ _ _ (data_name _) (alias_labels sy n lk t)).
Qed.

Local Lemma skip_runtime code name : runtime_name name = true ->
  Forall apart (symbolic_labels code) -> label_pc code name = None.
Proof.
  intro R. induction code as [|l code IH]; intro H; [reflexivity|].
  destruct l as [[|s]| | |]; cbn [label_pc seek]; try now rewrite IH.
  inversion H as [|? ? [S _] Tail]. destruct (String.eqb s name) eqn:E.
  - apply String.eqb_eq in E. subst s. congruence.
  - now rewrite (IH Tail).
Qed.

(** A call to a runtime helper cannot land in the compiled file.
    Even the adapters that the compiler appends after the last function
    avoid runtime names, whether or not other labels repeat. *)
Theorem runtime_external md outputs name :
  force_pieces (module_code_allocated md) = Some outputs ->
  runtime_name name = true -> label_pc (output_lines outputs) name = None.
Proof.
  intros Built R. apply skip_runtime; [exact R|]. rewrite (file_names _ _ _ _ Built).
  apply Forall_app. split; [apply collected, item_labels|].
  unfold thunk_names. destruct (lower_thunks _ _); [|constructor].
  apply collected. intro t. apply symbols_apart, thunks.
Qed.

Corollary compiled_external md code name :
  Gimso.compiles_to_amd64 md code -> runtime_name name = true -> label_pc code name = None.
Proof. intros (outputs & Built & -> & _) R. exact (runtime_external md outputs name Built R). Qed.
