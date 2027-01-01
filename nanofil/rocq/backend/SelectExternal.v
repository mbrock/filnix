(** A call through the procedure linkage table still looks for a
    label in the current file first. We show that the emitter keeps
    every definition outside the runtime's namespace. Every [[getter]]
    label belongs to a definition with the same printed name. *)

From Stdlib Require Import List String Ascii Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Fuse Layout EmitOps EmitInst EmitObject
  EmitThunk Emit EmitData Regs Amd64Labels Amd64EmitSymbols Amd64EmitDataLabels
  Amd64EmitListing Amd64StaticUsesLines Amd64Compiled Amd64AuditCompiler
  Amd64Flow Amd64ProcedureLoop Amd64Survives SelectNames.
From Nanofil Require Validate Semantics.
From Backend Require Gimso Amd64WordFile Amd64WordContract.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** Runtime names start with f or an underscore. The stronger test on
    the first character also covers helpers added under either prefix. *)
Definition runtime_name (s : string) :=
  match s with String c _ => Ascii.eqb c "f" || Ascii.eqb c "_" | _ => false end.

(** A constructor defines a forwarder, and a weak declaration only
    emits a directive. Neither can intercept an imported getter. *)
Definition getter_name it := match it with
  | IFunc f => Some (fn_name f)
  | IAlias n _ _ | IData n (LLocal | LExport | LWeak | LRo _ | LTls _) _ _ => Some n
  | _ => None end.

Section Labels.
Variable md : Syntax.module.
Definition owner s := exists it n, In it md /\ getter_name it = Some n /\ name_text n = s.
Local Definition apart (s : string) := runtime_name s = false /\ forall n, s = getter_symbol n -> owner n.
Local Definition safe_line l := match l with Label (LSym s) => apart s | _ => True end.
Local Definition clean := Forall safe_line.

Local Definition stem s := forall t, apart (s ++ t)%string.
Local Lemma suffix s t : stem s -> apart (s ++ t)%string.
Proof. intro H. apply H. Qed.

Local Lemma getter s : owner s -> apart (getter_symbol s).
Proof. intro O. split; [reflexivity|]. intros n E. injection E as <-. exact O. Qed.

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
  | |- apart ?s => first [split; [reflexivity|intros; discriminate] | apply getter; assumption | apply suffix; assumption]
  | |- stem _ => first [assumption | intro]
  | |- clean (match ?x with _ => _ end) => destruct x
  | |- clean ?xs => first [rules | match goal with IH : _ |- _ => simple apply IH end |
      let f := emitter xs in unfold f at 1]
  end.

Local Ltac scan rules := repeat (cbn beta iota zeta; fragment rules).
Local Ltac listing := scan ltac:(fail).

Local Lemma adapter ts ls g : stem g -> clean (adapter_stack ts ls g).
Proof. revert ls. induction ts; intros; cbn [adapter_stack]; listing. Qed.
Local Lemma registers ts ls g : stem g -> clean (adapter_registers ts ls g).
Proof. revert ls. induction ts; intros; cbn [adapter_registers]; listing. Qed.
Local Lemma stores os rs : clean (generic_reg_stores os rs).
Proof. revert rs. induction os; intros; cbn [generic_reg_stores]; listing. Qed.
Local Lemma copies os i : clean (generic_buffer_copies os i).
Proof. revert i. induction os; intros; cbn [generic_buffer_copies]; listing. Qed.
Local Lemma integers rs os : clean (generic_typed_gprs rs os).
Proof. revert os. induction rs; intros; cbn [generic_typed_gprs]; listing. Qed.
Local Lemma floats rs os : clean (generic_typed_xmms rs os).
Proof. revert os. induction rs; intros; cbn [generic_typed_xmms]; listing. Qed.
Local Lemma objects cx p impl : owner (cx_name cx) -> clean (function_object_lines cx p impl).
Proof.
  intro Own. scan ltac:(first [simple apply adapter | simple apply registers | simple apply stores |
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

(** The register emitter shares the loads, stores and setjmp code of
    the unoptimized one, so we check those lines first. *)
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

Local Lemma zeros n i : clean (zero_words n i).
Proof. revert i. induction n; intros; cbn [zero_words]; listing. Qed.
Local Lemma payload cx save ks i : clean (setjmp_payload_copy cx save ks i).
Proof. revert i. induction ks; intros; cbn [setjmp_payload_copy]; listing. Qed.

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
Local Lemma tail_lines f pl rc : owner (cx_name (rc_cx rc)) -> clean (allocated_tail f pl rc).
Proof. intro Own. scan ltac:(first [words | simple apply objects; exact Own]). Qed.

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
    simple apply float_out | simple apply payload | simple apply zeros]).
Qed.
Local Lemma arithmetic rc b i d k o args : clean (rlet_lines rc b i d k o args).
Proof. scan words. Qed.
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
  constructor; [split; [reflexivity|intros; discriminate]|]. rewrite !Forall_app.
  split; [apply collected; intro i; apply symbols_apart, instruction|].
  split; [apply symbols_apart, jump|exact IH].
Qed.

Local Lemma data_name n : owner n -> forall s, defines n s -> apart s.
Proof.
  intros O s H. destruct H as [s H| | |]; [destruct H| | |].
  all: try (apply getter; assumption).
  all: split; [reflexivity|intros; discriminate].
Qed.

Local Lemma context_name sy f pl rc : lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> name_text (fn_name f) = cx_name (rc_cx rc).
Proof.
  intros L C. unfold allocated_context in C. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection C as <-.
  rewrite <- (proj1 (Amd64WordFile.lowered_public _ _ _ L)). symmetry.
  exact (proj2 (Amd64WordContract.assigned_labels sy f pl (rev' ns) cm rm true)).
Qed.

Local Lemma item_labels sy it : In it md -> Forall apart (item_names sy it).
Proof.
  intro I. destruct it as [f| |n lk a xs|n lk t]; cbn [item_names].
  - destruct (lower_function sy f) as [pl|] eqn:L; [|constructor].
    destruct (allocated_context sy f pl) as [rc|] eqn:C; [|constructor]. rewrite !Forall_app.
    split; [apply symbols_apart, head_lines|]. split; [apply blocks|apply symbols_apart, tail_lines].
    exists (IFunc f),(fn_name f). split; [exact I|]. split; [reflexivity|].
    exact (context_name _ _ _ _ L C).
  - constructor.
  - destruct (getter_name (IData n lk a xs)) as [x|] eqn:D.
    + assert (x = n) by (destruct lk; inversion D; reflexivity). subst x.
      refine (labels_weaken _ _ _ (data_name _ _) (data_labels n lk a xs)).
      exists (IData n lk a xs),n. auto.
    + destruct lk; try discriminate; try solve [destruct xs; constructor].
      destruct xs as [|[| |s [| |]| |] [|i rest]]; try constructor; try discriminate.
      unfold data_lines,init_entry. destruct (init_runtime _) as [[ctor run]|]; [|exact (Forall_nil _)].
      destruct (init_priority _); apply Forall_cons; [split; [reflexivity|intros; discriminate]|constructor
        |split; [reflexivity|intros; discriminate]|constructor].
  - refine (labels_weaken _ _ _ (data_name _ _) (alias_labels sy n lk t)).
    exists (IAlias n lk t),n. auto.
Qed.

Local Lemma skip_label code name : (apart name -> False) ->
  Forall apart (symbolic_labels code) -> label_pc code name = None.
Proof.
  intro R. induction code as [|l code IH]; intro H; [reflexivity|].
  destruct l as [[|s]| | |]; cbn [label_pc seek]; try now rewrite IH.
  inversion H as [|? ? S Tail]. destruct (String.eqb s name) eqn:E.
  - apply String.eqb_eq in E. subst s. congruence.
  - now rewrite (IH Tail).
Qed.

Local Lemma external outputs name :
  force_pieces (module_code_allocated md) = Some outputs ->
  (apart name -> False) -> label_pc (output_lines outputs) name = None.
Proof.
  intros Built R. apply skip_label; [exact R|]. rewrite (file_names _ _ _ _ Built).
  apply Forall_app. split.
  { apply Forall_forall. intros s H. apply in_flat_map in H as (it & I & H).
    exact (proj1 (Forall_forall _ _) (item_labels (module_symbols md) it I) _ H). }
  unfold thunk_names. destruct (lower_thunks _ _); [|constructor].
  apply collected. intro t. apply symbols_apart, thunks.
Qed.
End Labels.

(** A call to a runtime helper cannot land in the compiled file.
    Even the adapters that the compiler appends after the last function
    avoid runtime names, whether or not other labels repeat. *)
Theorem runtime_external md outputs name :
  force_pieces (module_code_allocated md) = Some outputs ->
  runtime_name name = true -> label_pc (output_lines outputs) name = None.
Proof. intros Built R. apply (external _ _ _ Built). intros [S _]. congruence. Qed.

Theorem getter_external md outputs s : force_pieces (module_code_allocated md) = Some outputs ->
  ~ owner md s -> label_pc (output_lines outputs) (getter_symbol s) = None.
Proof. intros Built Missing. apply (external _ _ _ Built). intros [_ H]. exact (Missing (H s eq_refl)). Qed.

(** We also need the converse. Every function emits a getter, even
    when callers must enter through its generic adapter. Both ordinary
    data and thread-local data emit one before their slow paths. *)
Local Definition contains s ls := In s (symbolic_labels ls).
Local Lemma later s ls tail : contains s tail -> contains s (ls ++ tail).
Proof. unfold contains. rewrite symbolic_labels_app. intro H. apply in_or_app. now right. Qed.

Local Lemma earlier s ls tail : contains s ls -> contains s (ls ++ tail).
Proof. unfold contains. rewrite symbolic_labels_app. intro H. apply in_or_app. now left. Qed.

Local Lemma function_label cx p impl : contains (getter_symbol (cx_name cx)) (function_object_lines cx p impl).
Proof. unfold function_object_lines. destruct (pl_object p); apply later,earlier; now left. Qed.

Local Lemma tail_label f pl rc : contains (getter_symbol (cx_name (rc_cx rc))) (allocated_tail f pl rc).
Proof. unfold allocated_tail. cbn zeta. do 6 apply later. apply earlier,function_label. Qed.

Local Lemma typed_getter s ls : contains s (type_line s "function" :: label s :: ls).
Proof. now left. Qed.

Local Lemma global_label x lk a xs l flags : linkage_flags lk = Some (l,flags) ->
  contains (getter_symbol (name_text x)) (data_object x lk a xs).
Proof.
  intro E. unfold data_object. rewrite E. destruct (payload_items _ _ _) as [[payload size] rs].
  cbn zeta. do 10 apply later. apply earlier,typed_getter.
Qed.

Local Lemma tls_label x l a xs : contains (getter_symbol (name_text x)) (thread_local_object x l a xs).
Proof.
  unfold thread_local_object. cbv zeta. destruct (payload_items xs 0%Z []) as [[payload size] rs].
  do 7 apply later. apply earlier,typed_getter.
Qed.

Local Lemma emitted md os it n : force_pieces (module_code_allocated md) = Some os ->
  In it md -> getter_name it = Some n ->
  In (getter_symbol (name_text n)) (item_names (module_symbols md) it).
Proof.
  intros Built Member Name. destruct it as [f| |x lk a xs|x lk t]; try discriminate.
  - injection Name as <-. apply In_nth_error in Member as [i At].
    destruct (emitted_function_piece _ _ _ _ Built At) as (pl & code & L & Emit & _).
    destruct (allocated_body_at _ _ _ _ Emit) as (rc & post & C & _).
    cbn [item_names]. rewrite L,C. apply in_or_app. right. apply in_or_app. right.
    rewrite (context_name _ _ _ _ L C). apply tail_label.
  - destruct lk; try discriminate; injection Name as <-; cbn [item_names data_lines];
      first [apply tls_label | eapply global_label; reflexivity].
  - injection Name as <-. cbn [item_names]. unfold alias_lines. cbn zeta. rewrite !symbolic_labels_app.
    apply in_or_app. right. apply in_or_app. right. now left.
Qed.

Definition clear_spelling md s := negb (existsb (fun it => match getter_name it with
  | Some n => String.eqb (name_text n) s | None => false end) md).

Theorem exact_spelling md os s : force_pieces (module_code_allocated md) = Some os ->
  clear_spelling md s = true <-> label_pc (output_lines os) (getter_symbol s) = None.
Proof.
  intro Built. unfold clear_spelling. rewrite negb_true_iff,<- Bool.not_true_iff_false,existsb_exists.
  split.
  - intro Missing. apply (getter_external _ _ _ Built). intros (it & n & M & N & E).
    apply Missing. exists it. now rewrite N,E,String.eqb_refl.
  - intros Absent (it & M & Here). destruct (getter_name it) as [n|] eqn:N; [|discriminate].
    apply String.eqb_eq in Here. subst s.
    assert (Found : In (getter_symbol (name_text n)) (symbolic_labels (output_lines os))).
    { rewrite (file_names _ _ _ _ Built). apply in_or_app. left. apply in_flat_map.
      exists it. split; [exact M|exact (emitted _ _ _ _ Built M N)]. }
    revert Found Absent. generalize (getter_symbol (name_text n)) as key.
    induction (output_lines os) as [|l ls IH]; intros key Found Absent; [contradiction|].
    destruct l as [[|x]| | |]; cbn [label_pc seek] in Absent;
      try (destruct (label_pc ls key) eqn:P; [discriminate|exact (IH key Found P)]).
    destruct (String.eqb x key) eqn:E; [discriminate|]. destruct Found as [Eq|Rest].
    + subst x. now rewrite String.eqb_refl in E.
    + destruct (label_pc ls key) eqn:P; [discriminate|exact (IH key Rest P)].
Qed.

(** The C frontend uses atoms for global names. Dots in the names
    of string literals and local statics do not affect the getter
    prefix. Only definitions need a spelling check. *)
Definition atomic_definitions md := forall it n, In it md -> Validate.defined_name it = Some n ->
  n = TAtom (name_text n).

Theorem atom_import md outputs s : force_pieces (module_code_allocated md) = Some outputs ->
  atomic_definitions md -> Semantics.find_direct (TAtom s) md = None ->
  Semantics.find_alias (TAtom s) md = None -> Validate.data_named md (TAtom s) = false ->
  label_pc (output_lines outputs) (getter_symbol s) = None.
Proof.
  intros Built Atoms Direct Alias Data. apply (getter_external _ _ _ Built).
  intros (it & n & Member & Getter & E).
  assert (Def : Validate.defined_name it = Some n).
  { destruct it as [| |x lk a xs|]; try exact Getter; try discriminate. destruct lk; discriminate || exact Getter. }
  clear Getter. specialize (Atoms it n Member Def). rewrite E in Atoms. subst n.
  clear Built. unfold Validate.data_named in Data.
  induction md as [|a md IH]; [contradiction|]. destruct Member as [<-|M].
  - destruct a as [f|x t|x lk al ds|x lk t]; cbn [Semantics.find_direct] in Direct;
      cbn [Semantics.find_alias] in Alias; cbn [Validate.first_data_linkage] in Data.
    + injection Def as Eq. unfold name_eqb in Direct. rewrite Eq,term_eqb_refl in Direct. discriminate.
    + injection Def as Eq. subst x. unfold name_eqb in Direct. rewrite term_eqb_refl in Direct. discriminate.
    + destruct lk; try discriminate; injection Def as Eq; subst x;
        unfold name_eqb in Data; rewrite term_eqb_refl in Data; discriminate.
    + injection Def as Eq. subst x. unfold name_eqb in Alias. rewrite term_eqb_refl in Alias. discriminate.
  - apply IH; try assumption; destruct a as [f|x t|x lk al ds|x lk t];
      cbn [Semantics.find_direct] in Direct; cbn [Semantics.find_alias] in Alias;
      cbn [Validate.first_data_linkage] in Data; try assumption;
      try destruct lk; try match goal with H : context [name_eqb ?x ?y] |- _ => destruct (name_eqb x y) end;
      discriminate || assumption.
Qed.

Corollary compiled_external md code name :
  Gimso.compiles_to_amd64 md code -> runtime_name name = true -> label_pc code name = None.
Proof. intros (outputs & Built & -> & _) R. exact (runtime_external md outputs name Built R). Qed.
