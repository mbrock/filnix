(** A variadic call can use a thunk and a getter without leaving its file.
    We check their destinations and ask the loader for the words the
    thunk and adapter read from the function object. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Flow
  Amd64Procedure Amd64Step Amd64ProcedureLoop Amd64File Amd64Compiled SelectTerms SelectRuntime SelectCrossEdge
  FunctionImage ImageViews SelectDriver SelectFamilies SelectInvoke MarkCall Gimso SelectRouting.
From Backend Require Rows DirectManifest NextChoice SameFileVariadic SameFileVariadicRow
  SelectImport SelectScope Joint LibraryOffer Ownership SelectRun JointInvariant Sites RawPlan.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Local Abbreviation listing := (list (list (list line))).
Definition eligible i n := match find_direct n (program (files i)), fast_object (at_file V i) n,
  linked_word (rt (files i)) (impl_symbol 0 (name_text n) ++ ".body") 0 with
  | Some (Semantics.Defined g), None, Some _ => SelectInvoke.no_local_objects g
  | _,_,_ => false end.
Definition arm i (_ : listing) x := (fam_variadic (program (files i)) x &&
  SameFileVariadic.selected files units relocate V i x) &&
  match action x with
  | Instruction _ _ _ op => match decode_named (unmark op) with
    | Some (_,_,TEntry n (SigNumber _),_) => eligible i n
    | _ => false end
  | _ => false end.

Lemma raw_call i os k f pl rc ord eb off idx p sig r ws ch size cells need out :
  arm i os (Item k f pl rc (Instruction ord eb off (EPlain idx (RawPlan.dispatch p sig r ws ch size cells need out)))) = false.
Proof. destruct r,ord; reflexivity. Qed.

(** A private variadic function still needs an inventory row. Without
    a manifest owner that row makes [Sites.full] reject pointer calls
    even in other files. *)
Lemma separate i os x locate0 marks0 table : arm i os x = true ->
  Sites.full raw V providers locate0 marks0 table i os x = false.
Proof.
  unfold arm. rewrite !andb_true_iff. intros [[_ Pick] _].
  unfold Sites.full. destruct (Sites.check _ _ _ _ _ _ _ _ _ _) eqn:Check; [|reflexivity].
  exact (eq_trans (eq_sym Pick) (Sites.disjoint _ _ _ _ _ _ _ _ _ _ units relocate Check)).
Qed.

(** A call with no local definition cannot pass the local rule. This
    discharges the same missing-name case in both alias proofs. *)
Lemma missing i os n op a idx p f pl rc ord eb off : actions n op a ->
  find_direct n (program (files i)) = None ->
  arm i os (Item p f pl rc (Instruction ord eb off (EPlain idx (PAbi a)))) = false.
Proof.
  intros Act Miss. unfold arm,SameFileVariadic.selected. cbn [action]. apply andb_false_iff. left.
  apply andb_false_iff. right.
  destruct (decode_named _) as [[[[j dst] [m s|m [tag|r k]]] xs]|] eqn:Dec; try reflexivity.
  apply named_spec in Dec. assert (M : m = n).
  { destruct Act; cbn [unmark invokes app] in Dec; unfold named_op in Dec; try discriminate;
      injection Dec; intros; subst; reflexivity. }
  unfold SameFileVariadic.check. now rewrite M,Miss.
Qed.
Variable marks : id -> bool.
Hypothesis Good : forall i, built (files i).
Lemma routed i os n op a idx p f pl rc ord eb off k : actions n op a ->
  arm i os (Item p f pl rc (Instruction ord eb off (EPlain idx (PAbi a)))) = true ->
  owner n = Some k -> find_fn (env (files i)) n = None -> Joint.edge raw V providers marks i k = true.
Proof.
  intros Act Hit _ Miss. unfold find_fn in Miss.
  rewrite (proj1 (environment_base _ _ _ (proj2 (proj2 (proj2 (Good i)))))) in Miss.
  destruct (find_direct _ _) eqn:Here; [discriminate|].
  rewrite (missing _ _ _ _ _ _ _ _ _ _ _ _ _ Act Here) in Hit. discriminate.
Qed.

(** The six image checks resolve the body slot without reading the
    three words that the processor reads. For a generic function,
    [function_bytes] does not protect these words either. The emitter puts
    the zero signature and both local addresses in .data.rel.ro. The
    loader relocates the addresses before it makes the GNU RELRO segment
    read-only. It must preserve these words in every represented memory,
    just as it does for a packet call from another file. *)
Definition targets_by (local : id -> listing -> plan_item -> bool) := forall i os x, let A := files i in let md := program A in let w := at_file V i in
  force_pieces (module_code_allocated md) = Some os -> In x (items md) -> local i os x = true -> arm i os x = true ->
  forall ord eb off op idx d n sig args g b q body,
    action x = Instruction ord eb off op ->
    decode_named (unmark op) = Some (idx,d,TEntry n (SigNumber sig),args) ->
    SelectImport.variadic_site md n g -> function_lower w n = Some b ->
    label_pc (code A) (impl_symbol 0 (name_text n)) = Some q ->
    linked_word (rt A) (impl_symbol 0 (name_text n) ++ ".body") 0 = Some body ->
    SelectImport.generic_header w b (address_of (addr A) q) /\
    forall v m, represents_memory w v m -> accessible S64 body v = true /\
      forall pl p, Abi.lower_function (Abi.module_symbols md) g = Some pl ->
        label_pc (code A) (impl_symbol (pl_sig pl) (name_text n)) = Some p ->
        word_at v body = address_of (addr A) p.
Lemma disabled : targets_by Joint.disabled.
Proof. intros i os x A md w Build Member Hit. discriminate. Qed.

Lemma loader i os x : targets_by arm -> force_pieces (module_code_allocated (program (files i))) = Some os ->
  In x (items (program (files i))) -> arm i os x = true -> SameFileVariadic.loader files V i x.
Proof.
  intros Words Built X Pick ord eb off op idx d n sig args g Act Dec Site.
  pose proof (Words i os x Built X Pick Pick ord eb off op idx d n sig args g) as Read.
  apply andb_true_iff in Pick as [H Extra]. apply andb_true_iff in H as [_ H]. unfold SameFileVariadic.selected in H.
  rewrite Act,Dec in Extra. unfold eligible in Extra. rewrite (proj1 Site) in Extra.
  destruct (fast_object _ _) in Extra; [discriminate|].
  rewrite Act,Dec in H. unfold SameFileVariadic.check in H. rewrite (proj1 Site) in H. cbv zeta in H.
  destruct (function_lower _ _) as [b|] eqn:B in H; [|discriminate].
  destruct (label_pc _ _) as [q|] eqn:Q in H; [|discriminate].
  destruct (linked_word _ _ _) as [body|] eqn:Slot in Extra; [|discriminate].
  destruct (Read b q body Act Dec Site B Q Slot) as [Header Contents].
  exists b,body,(address_of (addr (files i)) q). split; [exact B|]. split; [exact Header|].
  split.
  - intros pc At. rewrite Q in At. now injection At as <-.
  - exact (conj Slot Contents).
Qed.

Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable root : id.
Variable first : function_call.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Local Abbreviation test := (id -> listing -> plan_item -> bool).
Variable pointer : test.
Definition Gates_by dyn := (forall i, built (files i)) /\
  Joint.checked_with raw units V providers locate relocate library provide marks dyn arm = true.

Lemma fixed dyn : Gates_by dyn -> targets_by arm ->
  Rows.fixed (extra:=nil) pointer raw locate units relocate V providers root first Linked Services arm.
Proof.
  intros [Built Pass] Words i D c os A md ge w Entry Ready Build a m Eq Policy x l pc u Site Cut Reach Track Hit.
  destruct Entry as (_ & _ & _ & Honest & _).
  assert (Family : SelectScope.all_on (family_with true false) md (fun _ => true) = true).
  { pose proof (proj1 (forallb_forall _ _) Pass i (Ownership.full _ i)) as T.
    unfold Joint.file_check_with in T. apply andb_true_iff in T as [_ T]. fold files A md in T.
    rewrite Build in T. apply andb_true_iff in T as [_ H]. rewrite SelectScope.all_functions.
    unfold all_in_family in *. rewrite forallb_forall in *. intros part Member. specialize (H part Member).
    destruct part; [|discriminate]. rewrite forallb_forall in *. intros y Y. specialize (H y Y).
    unfold Joint.selected_by in H. apply andb_true_iff in H as [H _]. now apply andb_true_iff in H as [H _]. }
  pose proof (loader i os x Words Build (proj1 Site) Hit) as Load.
  apply andb_true_iff in Hit as [Hit _]. apply andb_true_iff in Hit as [Call Pick].
  refine (SameFileVariadicRow.row files locate units relocate V L i D c false (fun _ => true)
    (Built i) Linked Honest Family os a m Build Eq (f_equal SelectRun.leaves Policy) x l pc u eq_refl _ _ Pick Load Site Cut Reach Track).
  - destruct (Built i) as (_ & [Plain Reads] & _). rewrite SelectScope.all_functions in Family.
    destruct (proj2 (SelectScope.whole (family_with true false) md) (conj Plain (conj Reads Family))) as (_ & _ & Closed & _).
    exact (SelectScope.outgoing_at _ _ _ Closed (proj1 Site) eq_refl).
  - unfold fam_variadic,thunk_family,thunk_for,thunk_with in Call. unfold thunk_with.
    destruct (action x); try discriminate.
    destruct (decode_named _) as [[[[j dst] [n s|n tag]] args]|]; try discriminate.
    destruct (nth_error _ _); try discriminate. destruct (local_objects _); [exact Call|discriminate].
Qed.
End Image.
