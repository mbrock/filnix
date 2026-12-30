(** When a program copies a global address, the linker may send the
    call to a [[getter]] in another file. We check that the file defines
    the object the caller expects. For example, Hello passes the address
    of close_stdout to atexit. The proof covers the getter call and lets
    the caller pass the pointer. It does not cover the later run of the
    registered function. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File Amd64ProcedureLoop
  Amd64Checks Gimso SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageEnvironment
  ImageRows ImageShift ImageInventory ImageSymbols.
From Backend Require Abi Plan EmitData SelectFunctionGet SelectGetterForm SelectWeak ImageGet
  ImageGetterRow ImageServices ImageCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** A first read can initialize the object. We accept data only when
    the initializer needs no further addresses from the linker. *)
Definition exported n ro it := match it with
  | IData k lk _ items => name_eqb k n &&
      match EmitData.linkage_flags lk, snd (EmitData.payload_items items 0 []) with
      | Some (tag,fs), [] => term_eqb tag (TAtom "export") && Bool.eqb ro (EmitData.has_readonly fs)
      | _,_ => false end
  | _ => false end.

Section Check.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable T : ImageEnvironment.table.
Variable index : id -> nat.
Variable source : id -> Syntax.module.
Variable listing : id -> list line.
Variable i : id.
Variable target : string -> option (id * nat).
Let md := source i.

Definition supplied r n := let s := getter_symbol (name_text n) in
  match provider r,target s with
  | None,None => true
  | Some k,Some (j,q) => Nat.eqb k (index j) &&
    match label_pc (listing j) s with
    | None => false
    | Some p => Nat.eqb p q && match value r with
      | Function _ => SelectFunctionGet.function_ok (source j) n
      | Data _ ro => existsb (exported n ro) (source j) end end
  | _,_ => false end.

Definition imported_row n := match named (functions T) n with
  | Some r => reads (index i) r && supplied r n
  | None => match named (rows T (index i)) n with
    | Some r => match value r with
      | Data _ _ => reads (index i) r && supplied r n
      | _ => false end
    | None => false end end.

Definition copy n := negb (Abi.weak_defined (Abi.module_symbols md) n) &&
  match find_alias n md with
  | Some _ => false
  | None => match Abi.getter_target (Abi.module_symbols md) n with
    | Plan.GetExternal _ => imported_row n | _ => true end end.

Definition checked := ImageGet.visible (listing i) && forallb (fun it => match it with
  | IFunc f => forallb (fun b => forallb (fun ins => match ins with
    | Let _ P Copy [Global n] => copy n | _ => true end) (b_insts b)) (fn_blocks f)
  | _ => true end) md.

Lemma copied n : checked = true -> copies_global md n ->
  Abi.weak_defined (Abi.module_symbols md) n = false /\ find_alias n md = None /\
  (forall k, Abi.getter_target (Abi.module_symbols md) n = Plan.GetExternal k -> imported_row n = true).
Proof.
  unfold checked. rewrite andb_true_iff,forallb_forall. intros [_ All] (f & b & d & F & B & I).
  specialize (All _ F). cbn beta iota in All. apply (proj1 (forallb_forall _ _) All) in B.
  apply (proj1 (forallb_forall _ _) B) in I. cbn beta iota in I. unfold copy in I.
  rewrite andb_true_iff,negb_true_iff in I. destruct I as [Weak Row]. split; [exact Weak|].
  destruct (find_alias n md); [discriminate|]. split; [reflexivity|]. intros k Get. now rewrite Get in Row.
Qed.

Variable L : ImageEnvironment.layout.
Let U := ImageEnvironment.relocate L T.
Variable H : helpers.
Hypothesis Tables : forall j, candidate T H (index j) (source j) <> None.
Hypothesis Valid : admissible L T.

Lemma reader r : In r (inventory T) -> reads (index i) r = true ->
  Term.lookup (key r) (globals U (index i)) = Some (pointer (shift L r)).
Proof.
  intros R Read. pose proof (moved L T Valid H (index i) md (Tables i)) as C. fold U in C.
  unfold candidate in C. destruct (_ && _)%bool eqn:Ok in C; [|contradiction].
  assert (In (shift L r) (rows U (index i))) as Here.
  { unfold U. rewrite rows_shift. apply in_map,filter_In. split; [exact R|]. unfold visible. now rewrite Read,orb_true_r. }
  exact (rows_lookup U H (index i) md (mkGenv md (globals U (index i)) free_res) (runtime U H (index i))
    (shift L r) ltac:(unfold candidate; now rewrite Ok) Here).
Qed.

Lemma moved_functions n : named (functions U) n = option_map (shift L) (named (functions T) n).
Proof.
  rewrite <- named_shift. unfold functions,U. cbn [inventory ImageEnvironment.relocate].
  f_equal. apply filter_map. intros r _. unfold shift. cbn. destruct (provider r),(value r); reflexivity.
Qed.

Lemma pointer_read n b : checked = true -> value_only_import md n -> lower U n = Some b ->
  Term.lookup n (globals U (index i)) = Some (mkPtr b (Fn n)).
Proof.
  intros Check [Copy [Get _]]. pose proof (proj2 (proj2 (copied n Check Copy)) n Get) as Row.
  unfold imported_row in Row. unfold lower. rewrite moved_functions.
  destruct (named (functions T) n) as [r|] eqn:N; [|discriminate].
  apply andb_true_iff in Row as [Read _]. destruct (ImageServices.named_function _ _ _ N) as (R & <- & a & Kind).
  rewrite (reader r R Read). cbn [option_map]. intros [= <-]. unfold pointer,shift. cbn. rewrite Kind.
  destruct (provider r); reflexivity.
Qed.

Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable reloc : id -> string -> option Z.
Variable V : @views count.
Variable D : footprint.
Variable seed : world.
Let w := active_world V i D.
Hypothesis View : at_file V i = view_of U (index i) seed.
Hypothesis Programs : forall j, program (files j) = source j.
Hypothesis Lines : forall j, code (files j) = listing j.
Hypothesis Globals : ge_globals (env (files i)) = globals U (index i).
Hypothesis Symbols : forall j, symbol_address (rt (files j)) = symbol U (index j).
Hypothesis Placed : forall j, symbols_ok T (index j) = true.

Lemma weak : checked = true -> SelectWeak.weak_links w md (env (files i)).
Proof.
  intro Check. split.
  - intros n Weak Copy. rewrite (proj1 (copied n Check Copy)) in Weak. discriminate.
  - split.
    + intros n k Alias Copy. rewrite (proj1 (proj2 (copied n Check Copy))) in Alias. discriminate.
    + intros n b Copy. unfold w,active_world. rewrite View,Globals. exact (pointer_read n b Check Copy).
Qed.

(** Where does the call land after the loader moves the image? The
    instance looks up each destination in the placement table and
    checks that the caller's symbol names the same address. Both
    addresses move by the same amount, so we can compare offsets
    without knowing the load bias. The instance must also show that
    library getters lie outside the image.

    For close_stdout this check identifies the getter that returns
    the function pointer. The proof stops short of the later call
    that the library makes when the program exits. *)
Definition getter_targets := forall n, copies_global md n -> SelectGetterForm.imported_ok md n = true ->
  let s := getter_symbol (name_text n) in forall x j q, reloc i s = Some x -> locate x = Some (j,q) ->
  i <> j -> symbol_address (rt (files i)) s = Some x /\ target s = Some (j,q).

Lemma crossing n u j q : getter_targets -> copies_global md n -> SelectGetterForm.imported_ok md n = true ->
  foreign files locate reloc i (ins0 "call" [plt (getter_symbol (name_text n))]) u = Some (j,q) ->
  let s := getter_symbol (name_text n) in i <> j /\ target s = Some (j,q) /\
    exists x, symbol_address (rt (files i)) s = Some x /\ locate x = Some (j,q).
Proof.
  intros Seen Copy Ok Hit. unfold foreign in Hit.
  set (s := getter_symbol (name_text n)) in *.
  assert (Dest : destination files locate reloc i (ins0 "call" [plt s]) u =
    match reloc i s with Some x => FunctionImage.lookup files locate i x | None => None end).
  { unfold destination,file_decode,local_call. cbn [helper_form ins0 plt].
    destruct (label_pc (code (files i)) s); reflexivity. }
  rewrite Dest in Hit. destruct (reloc i s) as [x|] eqn:X; [|discriminate]. unfold FunctionImage.lookup in Hit.
  destruct (line_at (addr (files i)) x); [destruct (Fin.eq_dec i i); congruence|].
  destruct (locate x) as [[k p]|] eqn:Found; [|discriminate].
  destruct (Fin.eq_dec i k) as [|Ne]; [discriminate|]. injection Hit as J Q. subst k p.
  destruct (Seen n Copy Ok x j q X Found Ne) as [Name Route]. split; [exact Ne|]. split; [exact Route|]. now exists x.
Qed.

Lemma provider_at r n j q : supplied r n = true -> target (getter_symbol (name_text n)) = Some (j,q) ->
  provider r = Some (index j) /\ label_pc (code (files j)) (getter_symbol (name_text n)) = Some q /\
  match value r with
  | Function _ => SelectFunctionGet.function_ok (program (files j)) n = true
  | Data _ ro => no_relocations files j n ro end.
Proof.
  unfold supplied. cbv zeta. intros Supply Route. rewrite Route in Supply. rewrite Lines,Programs.
  destruct (provider r) as [k|]; [|discriminate]. apply andb_true_iff in Supply as [Eq Rest].
  apply Nat.eqb_eq in Eq. subst k. split; [reflexivity|].
  destruct (label_pc _ _) as [p|]; [|discriminate]. apply andb_true_iff in Rest as [Pc Body].
  apply Nat.eqb_eq in Pc. subst p. split; [reflexivity|]. destruct (value r) as [g ro|]; [|exact Body].
  apply existsb_exists in Body as (it & Mem & Test). destruct it; try discriminate.
  unfold exported in Test. apply andb_true_iff in Test as [Key Test]. apply term_eqb_eq in Key. subst.
  destruct (EmitData.linkage_flags _) as [[tag fs]|] eqn:Flags; [|discriminate].
  destruct (snd _) eqn:Empty; [|discriminate]. apply andb_true_iff in Test as [Tag RO].
  apply term_eqb_eq in Tag. subst tag. apply Bool.eqb_prop in RO.
  unfold no_relocations. rewrite Programs. eauto 10.
Qed.

Lemma cache_read j r g ro : In r (inventory U) -> visible (index j) r = true -> value r = Data g ro ->
  cache_at U (index j) (key r) = Some (g,ro).
Proof.
  intros Mem Visible Kind. apply cache_hit.
  - exact (checked_caches _ _ _ _ (moved L T Valid H _ _ (Tables j))).
  - unfold caches. apply in_flat_map. exists r. split; [exact Mem|].
    unfold data,cache_name. rewrite Kind,Visible. now left.
Qed.

(** The caller reads the cache under the imported name. The provider
    uses that same name because it owns the object. *)
Lemma shared_data r g ro j : In r (inventory U) -> reads (index i) r = true ->
  provider r = Some (index j) -> value r = Data g ro ->
  imported_data w (key r) = Some (g,ro) /\
  symbol_address (rt (files j)) (".LpizlonatedGP_" ++ name_text (key r)) = Some (address g) /\
  symbol_address (rt (files j)) (data_object_symbol (name_text (key r))) = Some (payload_base g-16).
Proof.
  intros Mem Read Owner Kind. split.
  - unfold imported_data,w,active_world. rewrite View. cbn [rebind view_of imported_data_names data_cache].
    assert (Here : existsb (name_eqb (key r)) (imports U (index i)) = true).
    { apply existsb_exists. exists (key r). split; [|apply term_eqb_refl]. apply in_map,filter_In.
      split; [exact Mem|]. now rewrite Read,Kind. }
    rewrite Here. apply cache_read; [exact Mem|unfold visible; now rewrite Read,orb_true_r|exact Kind].
  - rewrite Symbols. apply cache_symbols with (ro:=ro); [now apply symbols_move|]. apply cache_read; [exact Mem| |exact Kind].
    unfold visible,owns. now rewrite Owner,Nat.eqb_refl.
Qed.

(** A library address has no image line, so it cannot satisfy the
    premise of [ImageGetterRow.resolution]. For a compiled provider,
    the caller can either call a function directly or just copy its
    pointer. Only the latter case needs [copied_import]. *)
Lemma resolved : checked = true -> ImageCalls.imports_ok T md = true -> built (files i) -> getter_targets ->
  forall n, copies_global md n -> SelectGetterForm.imported_ok md n = true ->
    ImageGetterRow.resolution files locate reloc V i D n.
Proof.
  intros Check Calls [ValidIR [_ [(os & Build & _) _]]] Seen n Copy Ok u j q Hit.
  rewrite Programs in ValidIR,Build. destruct (crossing n u j q Seen Copy Ok Hit) as (Ne & Route & Located).
  pose proof (proj1 (SelectGetterForm.imported_copy md os n ValidIR Build Ok) Copy) as Kind.
  assert (Get : Abi.getter_target (Abi.module_symbols md) n = Plan.GetExternal n).
  { destruct Kind as [[_ [Get _]]|(_ & _ & _ & Get & _)]; exact Get. }
  pose proof (proj2 (proj2 (copied n Check Copy)) n Get) as Row. unfold imported_row in Row.
  destruct (named (functions T) n) as [r|] eqn:N.
  - apply andb_true_iff in Row as [Read Supply].
    destruct (provider_at r n j q Supply Route) as (Owner & Label & Body).
    destruct (ImageServices.named_function _ _ _ N) as (_ & _ & a & FnRow). rewrite FnRow in Body.
    split; [exact (conj Ne (conj Label Located))|]. left.
    assert (Lower : lower U n = Some (ptr_addr (pointer (shift L r)))).
    { unfold lower. now rewrite moved_functions,N. }
    eexists. unfold function_binding,copied_import. cbv zeta. rewrite Programs,Globals,Symbols.
    split.
    + destruct Kind as [Value|Outside]; [right|now left]. split; [exact Value|exact (pointer_read n _ Check Value Lower)].
    + split; [exact Body|]. unfold w,active_world. rewrite View. split.
      * change (foreign_function U n = true). unfold foreign_function. rewrite moved_functions,N.
        unfold reads in Read. cbn [option_map readers shift]. destruct (readers r); [discriminate|reflexivity].
      * split; [exact Lower|]. apply function_symbol; [now apply symbols_move|exact Lower].
  - destruct (named (rows T (index i)) n) as [r|] eqn:R; [|discriminate].
    destruct (value r) as [g ro|] eqn:DataRow; [|discriminate]. apply andb_true_iff in Row as [Read Supply].
    destruct (provider_at r n j q Supply Route) as (Owner & Label & Body). rewrite DataRow in Body.
    split; [exact (conj Ne (conj Label Located))|]. right.
    destruct Kind as [Value|Outside].
    2: { pose proof (ImageCalls.imported_before _ _ _ Calls Outside) as Before.
         unfold foreign_function in Before. rewrite N in Before. discriminate. }
    destruct (named_spec _ _ _ R) as (_ & Mem & Key). apply filter_In in Mem as [Mem _].
    set (h := Cache (bias L + address g) (bias L + payload_base g)).
    assert (Moved : value (shift L r) = Data h ro) by (unfold shift; cbn; now rewrite Owner,DataRow).
    assert (Member : In (shift L r) (inventory U)) by (apply in_map; exact Mem).
    destruct (shared_data _ h ro j Member Read Owner Moved) as (Import & GP & Obj).
    change (key (shift L r)) with (key r) in Import,GP,Obj. rewrite Key in Import,GP,Obj.
    exists h,ro. split; [|now split]. unfold data_binding. cbv zeta. rewrite Programs,Globals.
    split; [exact Value|]. exists ro. split.
    + destruct Body as (lk & a & items & fs & I & Flags & RO & _). unfold defines_data. eauto 10.
    + split; [exact Import|]. split; [exact GP|]. split; [exact Obj|].
      pose proof (reader r Mem Read) as Ptr. unfold pointer in Ptr. now rewrite Key,Moved in Ptr.
Qed.
End Check.

(** A check on one copy of a program tells us nothing about another
    copy that might have different symbols. Hello builds the image
    and checks its calls from the same generated files. That makes
    both sides of the first five equations identical. The proof reuses
    the caller's compilation proof and assumes that the loader chooses
    addresses in the range that [admissible] allows.

    The checker reads the generated files to verify the copies, calls,
    global pointers and symbol names. Rocq computes [checked],
    [ImageCalls.imports_ok], [candidate] and [symbols_ok] on those files.
    The proof of [getter_targets] also needs the linked program's
    relocation and placement tables. *)
Theorem ordinary_getters {count} (T : ImageEnvironment.table) (index : Fin.t count -> nat)
    source listing i target L H (files : Fin.t count -> file) locate reloc V D seed :
  let U := ImageEnvironment.relocate L T in
  (forall j, program (files j) = source j) ->
  (forall j, code (files j) = listing j) ->
  ge_globals (env (files i)) = globals U (index i) ->
  (forall j, symbol_address (rt (files j)) = symbol U (index j)) ->
  at_file V i = view_of U (index i) seed ->
  (forall j, candidate T H (index j) (source j) <> None) ->
  (forall j, symbols_ok T (index j) = true) ->
  admissible L T -> checked T index source listing i target = true ->
  ImageCalls.imports_ok T (source i) = true -> built (files i) ->
  getter_targets source i target files locate reloc ->
  SelectWeak.weak_links (active_world V i D) (program (files i)) (env (files i)) /\
  ImageGet.visible (code (files i)) = true /\
  forall n, copies_global (program (files i)) n -> SelectGetterForm.imported_ok (program (files i)) n = true ->
    ImageGetterRow.resolution files locate reloc V i D n.
Proof.
  intros U Programs Lines Globals Symbols View Tables Placed Valid Check Calls Built Targets.
  rewrite Programs,Lines. split.
  - exact (weak T index source listing i target L H Tables Valid files V D seed View Globals Check).
  - split; [apply andb_true_iff in Check as [Visible _]; exact Visible|].
    exact (resolved T index source listing i target L H Tables Valid files locate reloc V D seed
      View Programs Lines Globals Symbols Placed Check Calls Built Targets).
Qed.
