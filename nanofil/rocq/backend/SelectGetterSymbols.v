(** The compiler can send a [[getter]] through the procedure linkage
    table even when this file defines its target. We recover the
    compiler's actual symbol table and separate definitions, aliases
    and imports before testing the emitted code. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Fuse Abi Layout Emit Regs Amd64Survives
  Amd64EmitAllocation Amd64Compiled Amd64StaticUsesLines Amd64AuditCompiler Amd64ProcedureLoop SelectDriver SelectGetterForm
  SelectGetterItems SelectFunctionGet SelectCold SelectWeak SelectFamilies.
From Backend Require ResultRow SelectOperands SelectObligations Amd64EmitGlobals
  Amd64ByteOpenLookup SelectOutsideForm Amd64File EmitData Amd64Asm Amd64Word.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The instruction selector can combine two instructions. A plain
    getter still belongs to a single block of the original plan. *)
Lemma decision sy f pl eb idx k d : lower_function sy f = Some pl ->
  In eb (allocated_blocks pl) -> In (get idx k d) (eb_insts eb) ->
  getter_target sy (global k) = k.
Proof.
  intros Low B I. rewrite allocated_blocks_map in B. apply in_map_iff in B as (pb & <- & B).
  apply (proj1 (SelectOperands.block_bound d _ pb nm_empty) idx _) in I.
  destruct (lowered_blocks _ _ _ Low) as (payload & reads & _ & Blocks).
  assert (Origin : exists b, block_lowered sy f (pl_return pl) payload reads b pb).
  { clear -Blocks B. induction Blocks as [|x y xs ys Here More IH]; [contradiction|].
    destruct B as [<-|B]; [now exists x|now apply IH]. }
  destruct Origin as (b & _ & _ & _ & fs & _ & L).
  destruct (ResultRow.all_some_in _ _ _ _ L I) as (fi & _ & E).
  unfold lower_inst in E. repeat match type of E with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate.
  all: try match type of E with context [small_copy ?sy ?n ?r ?args] =>
    destruct (small_copy sy n r args) as [filter|]; [destruct filter|]; discriminate end.
  injection E as <- <-. f_equal. unfold getter_target. destruct (_ && _), (nm_mem s (sy_weak sy)); reflexivity.
Qed.

Definition present sy n := nm_mem n (sy_funcs sy) || nm_mem n (sy_data sy).
Definition names n it := match it with
  | IAlias _ _ _ => false
  | _ => match defined_name it with Some x => name_eqb n x | None => false end end.

Lemma insert sy n it : (match it with IOutside _ _ => false | _ => true end) = true ->
  present (ResultRow.add_item sy it) n = names n it || present sy n.
Proof.
  assert (Hit : forall A x (m : nmap A), nm_mem x m = true -> name_eqb n x || nm_mem n m = nm_mem n m).
  { intros A x m H. destruct (name_eqb n x) eqn:E; [|reflexivity]. apply term_eqb_eq in E. now subst x. }
  assert (Swap : forall a b c, a || (b || c) = b || (a || c)) by (intros [] [] []; reflexivity).
  destruct it as [f| |x lk al ds|]; [|discriminate| |reflexivity]; intros _;
    unfold present,names; cbn [ResultRow.add_item defined_name].
  - destruct (nm_mem (fn_name f) _) eqn:E; cbn [sy_funcs sy_data]; [rewrite orb_assoc,Hit by exact E|rewrite nm_mem_add,orb_assoc]; reflexivity.
  - destruct lk,ds; try reflexivity; destruct (nm_mem x (sy_data sy)) eqn:E; cbn [sy_funcs sy_data];
      rewrite (Swap (name_eqb n x)); (now rewrite (Hit _ x _ E)) || now rewrite nm_mem_add.
Qed.

Lemma inventory md n : valid md = Some true -> present (module_symbols md) n = existsb (names n) md.
Proof.
  unfold valid. destruct (existsb _ md) eqn:No; [discriminate|]. intros _.
  assert (Run : forall sy, present (fold_left ResultRow.add_item md sy) n = existsb (names n) md || present sy n).
  { induction md as [|it md IH]; intro sy; [reflexivity|]. cbn [existsb] in No. apply orb_false_iff in No as [Here Tail].
    cbn [fold_left existsb]. rewrite (IH Tail),insert by now destruct it.
    destruct (names n it), (existsb (names n) md); reflexivity. }
  rewrite <- (orb_false_r (existsb _ _)). exact (Run (mkSymbols nm_empty nm_empty nm_empty)).
Qed.

Lemma unique md n a b : valid md = Some true -> In a md -> In b md ->
  defined_name a = Some n -> defined_name b = Some n -> a = b.
Proof.
  intros V A B X Y. apply In_nth_error in A as [i A]. apply In_nth_error in B as [j B].
  assert (Before : forall i j it, (i < j)%nat -> nth_error md i = Some it -> In it (firstn j md)).
  { intros p q it Lt At. apply nth_error_In with p. now rewrite nth_error_firstn,(proj2 (Nat.ltb_lt _ _) Lt). }
  destruct (Nat.lt_trichotomy i j) as [Lt|[Eq|Lt]].
  - exact (False_rect _ (Amd64EmitGlobals.validated_fresh _ _ _ _ V B Y a (Before _ _ _ Lt A) X)).
  - congruence.
  - exact (False_rect _ (Amd64EmitGlobals.validated_fresh _ _ _ _ V A X b (Before _ _ _ Lt B) Y)).
Qed.

Lemma direct md n : valid md = Some true -> find_direct n md = None \/
  exists f, find_direct n md = Some (Defined f) /\ In (IFunc f) md /\ fn_name f = n.
Proof.
  unfold valid. destruct (existsb _ md) eqn:No; [discriminate|]. intros _.
  induction md as [|it md IH]; [now left|]. cbn [existsb] in No. apply orb_false_iff in No as [Here Tail].
  specialize (IH Tail). destruct it as [f| | |]; try discriminate; cbn [find_direct].
  1: destruct (name_eqb (fn_name f) n) eqn:E.
  1: { apply term_eqb_eq in E. right. exists f. cbn [In]. auto. }
  all: destruct IH as [H|(g & F & I & N)]; [now left|right; exists g; cbn [In]; auto].
Qed.

Definition supported it := match it with
  | IFunc f => negb (setjmp_func f)
  | IData _ lk _ ds => match EmitData.linkage_flags lk with
    | Some _ => Amd64Asm.immediate_fits Amd64Word.S32 (Zlength (rev' (snd (EmitData.payload_items ds 0 []))))
    | None => false end
  | _ => false end.

(** A definition has just one owner. For a function, the selector
    excludes setjmp. For data, it checks the getter layout and the
    immediate that records the number of relocations. *)
Lemma owner md n it : valid md = Some true -> In it md -> defined_name it = Some n ->
  object_ok md n = supported it.
Proof.
  intros V I N. apply eq_true_iff_eq. unfold object_ok. rewrite orb_true_iff. split.
  - intros [Data|Fn].
    + destruct (checked_getter _ _ Data) as (lk & al & ds & l & flags & M & L & Fits).
      rewrite (unique _ _ _ _ V I M N ltac:(destruct lk; discriminate || reflexivity)).
      cbn [supported]. now rewrite L.
    + unfold defined_here in Fn. destruct (direct _ n V) as [E|(f & E & M & Eq)]; rewrite E in Fn; [discriminate|].
      rewrite (unique _ _ _ _ V I M N ltac:(cbn [defined_name]; now rewrite Eq)). now apply andb_true_iff in Fn as [_ Fn].
  - destruct it as [f| |x lk al ds|]; try discriminate.
    + intro Ok. injection N as <-. right. unfold defined_here,name_eqb. now rewrite (Amd64ByteOpenLookup.valid_member_direct _ _ V I),term_eqb_refl.
    + intro Ok. assert (x = n) by (destruct lk; try discriminate; now injection N). subst x.
      left. apply existsb_exists. eexists. split; [exact I|]. unfold name_eqb. now rewrite term_eqb_refl.
Qed.

Lemma lookup md n : valid md = Some true ->
  present (module_symbols md) n = func_named md n || data_named md n /\
  func_named md n = match find_direct n md with Some _ => true | None => false end.
Proof.
  intro V. rewrite (inventory _ _ V). unfold valid in V. destruct (existsb _ md) eqn:No; [discriminate|]. clear V.
  assert (Sym : forall x, name_eqb n x = name_eqb x n).
  { intro x. destruct (name_eqb n x) eqn:E,(name_eqb x n) eqn:F; try reflexivity;
      [apply term_eqb_eq in E|apply term_eqb_eq in F]; subst x; unfold name_eqb in *; rewrite term_eqb_refl in *; discriminate. }
  induction md as [|it md IH]; [now split|]. cbn [existsb] in No. apply orb_false_iff in No as [Here Tail].
  destruct (IH Tail) as [P D]. cbn [existsb]. rewrite P. unfold func_named,data_named in *.
  destruct it as [f| |x lk al ds|]; try discriminate; cbn [names defined_name first_func_linkage first_data_linkage find_direct].
  - rewrite Sym. destruct (name_eqb _ _); [now split|now split].
  - destruct lk; try (now split); rewrite Sym; destruct (name_eqb _ _); try rewrite orb_true_r; now split.
  - now split.
Qed.

Lemma alias_target md n t : valid md = Some true -> find_alias n md = Some t ->
  present (module_symbols md) n = false /\ present (module_symbols md) t = true.
Proof.
  intros V A. rewrite (proj1 (lookup _ n V)), (proj1 (lookup _ t V)).
  assert (Member : exists lk, In (IAlias n lk t) md).
  { clear -A. induction md as [|it md IH]; [discriminate|]. destruct it as [| | |x lk y]; cbn [find_alias] in A.
    4: { destruct (name_eqb x n) eqn:E.
      - apply term_eqb_eq in E. subst x. injection A as ->. exists lk. now left.
      - destruct (IH A) as [l I]. exists l. now right. }
    all: destruct (IH A) as [l I]; exists l; now right. }
  destruct Member as [lk I]. unfold valid,valid_items in V. destruct (existsb _ _); [discriminate|].
  injection V as V. apply andb_true_iff in V as [_ V]. rewrite forallb_forall in V. specialize (V _ I).
  change (valid_alias md n lk t = true) in V. unfold valid_alias in V.
  apply andb_true_iff in V as [H T]. apply andb_true_iff in H as [_ H]. apply negb_true_iff in H.
  split; [exact H|]. unfold data_named. destruct (func_named md t); [reflexivity|].
  destruct (first_data_linkage _ _); [reflexivity|discriminate].
Qed.

Definition accepts md n := existsb (fun it => names n it && supported it) md.

Lemma definition md n : valid md = Some true -> present (module_symbols md) n = true ->
  object_ok md n = accepts md n.
Proof.
  intros V P. rewrite (inventory _ _ V) in P. apply existsb_exists in P as (it & I & N).
  assert (Own : forall a, In a md -> names n a = true -> object_ok md n = supported a).
  { intros a M H. apply (owner _ _ _ V M). unfold names in H.
    destruct a; try discriminate; destruct (defined_name _) as [y|] eqn:E; try discriminate;
      apply term_eqb_eq in H; now subst y. }
  apply eq_true_iff_eq. unfold accepts. rewrite existsb_exists. split.
  - intro Ok. exists it. now rewrite N,<- (Own _ I N),Ok.
  - intros (a & M & Test). apply andb_true_iff in Test as [H S]. now rewrite (Own _ M H).
Qed.

Definition alias_ok md os n t :=
  existsb (fun it => match it with IAlias x (TAtom "weak") y => name_eqb n x && name_eqb t y
                                  | _ => false end) md &&
  (accepts md t && match label_pc (output_lines os) (getter_symbol (name_text n)) with
    | Some pc => SelectOutsideForm.span os md pc (alias_body md t)
    | None => false end).

Definition remaining md os k := match k with
  | GetLocal n => accepts md n
  | GetWeak _ => false
  | GetExternal n =>
    if present (module_symbols md) n then accepts md n else
    match find_alias n md with
    | Some t => alias_ok md os n t
    | None => negb (is_free_name n) && outside_code (output_lines os) (getter_symbol (name_text n))
    end end.

(** A weak definition uses the same object test as a local one.
    A real import has neither a definition nor an alias. Its name
    must avoid the two special deallocators and its getter label
    must be absent from this file. *)
Theorem classify md os k : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  getter_target (module_symbols md) (global k) = k -> linkage_ok md k = remaining md os k.
Proof.
  intros V Built Target. destruct k as [n|n|n]; [|reflexivity|]; cbn [global] in Target.
  - assert (P : present (module_symbols md) n = true).
    { unfold getter_target in Target. fold (present (module_symbols md) n) in Target.
      destruct (present _ _); [reflexivity|]. destruct (nm_mem n (sy_weak (module_symbols md))); discriminate. }
    cbn [linkage_ok remaining]. unfold function_ok. rewrite Target. exact (definition _ _ V P).
  - cbn [linkage_ok remaining]. unfold plt_ok,imported_ok,weak_ok. rewrite Target,Built.
    destruct (lookup _ n V) as [Count Direct]. rewrite Direct in Count.
    destruct (find_alias n md) as [t|] eqn:A.
    + destruct (alias_target _ _ _ V A) as [Missing P].
      assert (Last : find_alias t md = None).
      { destruct (find_alias t md) eqn:T; [|reflexivity]. pose proof (proj1 (alias_target _ _ _ V T)). congruence. }
      rewrite Missing,Last,(definition _ _ V P). now destruct (find_direct n md).
    + unfold getter_target in Target. fold (present (module_symbols md) n) in Target.
      destruct (present _ _) eqn:P.
      * assert (W : weak_defined (module_symbols md) n = true) by (destruct (weak_defined _ _); [reflexivity|discriminate]).
        rewrite W,(definition _ _ V P). destruct (find_direct n md); [reflexivity|].
        destruct (data_named md n); [now rewrite andb_false_r|discriminate].
      * assert (W : weak_defined (module_symbols md) n = false).
        { unfold weak_defined. unfold present,nm_mem in P. destruct (nm_find _ _), (nm_find n (sy_data (module_symbols md))); discriminate || reflexivity. }
        rewrite W. destruct (find_direct n md); [discriminate|]. destruct (data_named md n); [discriminate|].
        unfold name_eqb. rewrite term_eqb_refl,orb_false_r. reflexivity.
Qed.

Theorem enumerated md os x n eb off idx k d : valid md = Some true ->
  force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  action x = Instruction n eb off (get idx k d) ->
  (fam_get md x = true <-> remaining md os k = true /\ cx_base (rc_cx (context x)) <= 2147483656).
Proof.
  intros V Built Member Act. rewrite (SelectGetterItems.structural _ _ _ _ _ _ _ _ _ V Built Member Act).
  enough (D : getter_target (module_symbols md) (global k) = k) by now rewrite (classify _ _ _ V Built D).
  apply (SelectObligations.enumerated Built) in Member as
    (i & f & pl & rc & code & u & At & _ & Low & C & _ & _ & -> & Need).
  cbn [action] in Act. subst u.
  destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
  injection Eq as <- <- <- <-. exact (decision _ _ _ _ _ _ _ Low (nth_error_In _ _ Block) (nth_error_In _ _ Op)).
Qed.

(** The integer 1 and the atom named 1 have different identities
    in the IR. They print the same getter label. Adding the integer
    definition changes the file lookup without changing the choice
    of an external getter for the atom. *)
Section Examples.
Import IRNotation.
Definition fetch := ir_fn{ "export" "fetch"() -> (RClass P) {
  @"start": %"p":P = Copy $"1" => ret %"p" } }.
Definition release := ir_fn{ "export" "release"() -> (RClass P) {
  @"start": %"p":P = Copy $"free" => ret %"p" } }.

Definition probe md := match valid md, force_pieces (module_code_allocated md) with
  | Some true, Some os => flat_map (fun x => match action x with
      | Instruction _ _ _ (EPlain _ (PAbi [AOrigin; AGetter k _])) =>
        [(k, outside_code (output_lines os) (getter_symbol (name_text (global k))), fam_get md x)]
      | _ => [] end) (items md)
  | _,_ => [] end.

Example collision : probe [IFunc fetch] = [(GetExternal (TAtom "1"),true,true)] /\
  probe [IFunc fetch; IData (TInt 1) LLocal 8 [Zero 8]] = [(GetExternal (TAtom "1"),false,false)].
Proof. vm_compute. now split. Qed.

Example deallocator : probe [IFunc release] = [(GetExternal free_name,true,false)].
Proof. vm_compute. reflexivity. Qed.

Example thread_local : probe [IFunc fetch; IData (TAtom "1") (LTls (TAtom "export")) 8 [Zero 8]] =
  [(GetLocal (TAtom "1"),false,false)].
Proof. vm_compute. reflexivity. Qed.

Example exported_alias : probe [IFunc fetch; IAlias (TAtom "1") (TAtom "export") (TAtom "fetch")] =
  [(GetExternal (TAtom "1"),false,false)].
Proof. vm_compute. reflexivity. Qed.

Definition saves := ir_fn{ "export" "1"(P %"buf") -> (RClass W) {
  @"start": %"r":W = (Setjmp SjSetjmp) %"buf", #0 => ret %"r" } }.
Example setjmp_target : probe [IFunc fetch; IFunc saves] = [(GetLocal (TAtom "1"),false,false)].
Proof. vm_compute. reflexivity. Qed.

Definition alias := IAlias (TAtom "1") (TAtom "weak") (TAtom "fetch").
Example alias_collision : probe [IFunc fetch; alias] = [(GetExternal (TAtom "1"),false,true)] /\
  probe [IFunc fetch; IData (TInt 1) LLocal 8 [Zero 8]; alias] = [(GetExternal (TAtom "1"),false,false)].
Proof. vm_compute. now split. Qed.
End Examples.
