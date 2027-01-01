(** Which getter names can escape the image table's uniqueness check?
    Every data definition has a visible row. A function whose address
    nobody takes and an alias can still define a label that intercepts
    an import with a different IR name. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Nanofil Require IRNotation.
From Backend Require Import Plan Abi Layout ImageEnvironment SelectGetterSymbols SelectGetterSource.
From Backend Require ImageRows EmitData SelectGetterAlias SelectExternal Encode Amd64Compiled
  Amd64AuditCompiler Regs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition clear_code md n := negb (existsb (fun it => match it with
  | IFunc f => String.eqb (name_text (fn_name f)) (name_text n)
  | IAlias x _ _ => String.eqb (name_text x) (name_text n)
  | _ => false end) md).

Definition unshadowed md k := match k with GetExternal n => clear_code md n | _ => true end.

Definition scan md (test : Plan.getter -> bool) := forallb (fun it => match it with
  | IFunc f => setjmp_func f || forallb (fun b => forallb (fun i => match i with
      | Let _ P Copy [Global n] => test (getter_target (module_symbols md) n)
      | _ => true end) (b_insts b)) (fn_blocks f)
  | _ => true end) md.

Section File.
Context {T H i md ge rt} (Accepted : candidate T H i md = Some (ge,rt)).
Let rs := rows T i.

Local Lemma checks : ImageEnvironment.unique (map (fun r => name_text (key r)) rs) = true /\
  forallb (fits T i) rs = true /\ forallb (item_ok md i rs) md = true.
Proof.
  unfold candidate in Accepted. destruct (_ && _)%bool eqn:E in Accepted; [|discriminate].
  rewrite !andb_true_iff in E. unfold rs. tauto.
Qed.

Local Lemma checked it : In it md -> item_ok md i rs it = true.
Proof. exact (proj1 (forallb_forall _ _) (proj2 (proj2 checks)) it). Qed.

(** The file reads an import and owns its data definitions. Equal
    spellings would force both uses onto the same row. The table
    forbids a file from both owning and reading that row. *)
Local Lemma distinct n r : named rs n = Some r -> reads i r = true ->
  SelectExternal.clear_spelling md (name_text n) = clear_code md n.
Proof.
  intros Named Read. destruct (ImageRows.named_spec _ _ _ Named) as (_ & R & Key).
  unfold SelectExternal.clear_spelling,clear_code. f_equal. apply eq_true_iff_eq. rewrite !existsb_exists.
  assert (Data : forall x lk a xs, In (IData x lk a xs) md ->
    match SelectExternal.getter_name (IData x lk a xs) with
    | Some y => String.eqb (name_text y) (name_text n) | None => false end = false).
  { intros x lk a xs M. pose proof (checked _ M) as D. cbn [item_ok] in D.
    destruct (EmitData.linkage_flags lk) as [[tag flags]|] eqn:L.
    - destruct (named rs x) as [s|] eqn:N; [|discriminate]. rewrite !andb_true_iff in D.
      destruct (ImageRows.named_spec _ _ _ N) as (_ & S & K).
      assert (Different : String.eqb (name_text x) (name_text n) = false).
      { destruct (String.eqb _ _) eqn:E; [|reflexivity]. apply String.eqb_eq in E.
        pose proof (ImageRows.single (fun p => name_text (key p)) rs r (proj1 checks) R) as One.
        assert (Same : In s [r]).
        { rewrite <- One. apply filter_In. split; [exact S|]. now rewrite Key,K,E,String.eqb_refl. }
        destruct Same as [<-|[]]. pose proof (proj1 (forallb_forall _ _) (proj1 (proj2 checks)) _ R) as F.
        unfold fits in F. rewrite (proj1 (proj1 (proj1 D))),Read in F. discriminate. }
      destruct lk; discriminate || exact Different.
    - destruct lk,xs; discriminate || reflexivity. }
  split; intros (it & M & E); exists it; split; try exact M;
    destruct it as [| |x lk a xs|]; try exact E; [now rewrite (Data _ _ _ _ M) in E|discriminate].
Qed.

Hypothesis V : valid md = Some true.
Hypothesis Ordinary : forall f, In (IFunc f) md -> setjmp_func f = false.

(** Every local object is either an ordinary function or a data
    definition with an initializer that the image checker accepts.
    An external variadic declaration contributes no definition. *)
Local Lemma local n : present (module_symbols md) n = true -> SelectGetterSource.object md n = true.
Proof.
  rewrite (inventory md n V). intro P. apply existsb_exists in P as (it & M & N).
  unfold SelectGetterSource.object. apply existsb_exists. exists it. rewrite N. split; [exact M|].
  destruct it as [f|x t|x lk a xs|]; try discriminate.
  - cbn [ordinary]. now rewrite (Ordinary f M).
  - exfalso. unfold valid in V. destruct (existsb _ _) eqn:Out; [discriminate|].
    apply Bool.not_true_iff_false in Out. apply Out. apply existsb_exists. exists (IOutside x t). auto.
  - pose proof (checked _ M) as D. cbn [item_ok] in D. cbn [ordinary].
    destruct (EmitData.linkage_flags lk) as [[tag flags]|] eqn:L; [reflexivity|].
    destruct lk,xs; discriminate.
Qed.

Lemma copy n : copy_ok md i rs n = true -> let k := getter_target (module_symbols md) n in
  SelectGetterSource.target md k = SelectGetterAlias.spelling md k /\
  SelectGetterSource.target md k = unshadowed md k.
Proof.
  unfold copy_ok. destruct (named rs n) as [r|] eqn:N; [|discriminate].
  unfold getter_target. fold (present (module_symbols md) n).
  destruct (present _ _ && _) eqn:P.
  - apply andb_true_iff in P as [P _]. intro C. cbn [SelectGetterSource.target SelectGetterAlias.spelling unshadowed].
    now rewrite (local _ P).
  - destruct (nm_mem _ _); [discriminate|]. destruct (find_direct n md) eqn:D; [discriminate|].
    destruct (find_alias n md) eqn:A; [discriminate|]. rewrite !andb_true_iff,!negb_true_iff.
    intros [[[Read Data] Free] _]. destruct (SelectGetterSymbols.lookup md n V) as [Lookup Direct].
    rewrite Direct,D,Data in Lookup. cbn [SelectGetterSource.target SelectGetterAlias.spelling unshadowed].
    rewrite Lookup,Free,A,(distinct _ _ N Read). now split.
Qed.

Local Lemma same {A} (p q : A -> bool) xs :
  (forall x, In x xs -> p x = q x) -> forallb p xs = forallb q xs.
Proof.
  intro Eq. apply eq_true_iff_eq. rewrite !forallb_forall. split; intros All x M;
    [rewrite <- (Eq x M)|rewrite (Eq x M)]; now apply All.
Qed.

Local Lemma copies test : (forall n, copy_ok md i rs n = true ->
  let k := getter_target (module_symbols md) n in SelectGetterSource.target md k = test k) ->
  covered md = scan md test.
Proof.
  intro Eq. unfold covered,scan. apply same. intros it M. destruct it as [f| | |]; try reflexivity.
  pose proof (checked _ M) as C. cbn [item_ok] in C. f_equal. apply same. intros b B.
  apply forallb_forall with (x:=b) in C; [|exact B]. apply same. intros op I.
  apply forallb_forall with (x:=op) in C; [|exact I].
  destruct op as [d k o args| | | | | | | | | |]; try reflexivity.
  destruct k; try reflexivity. destruct o; try reflexivity.
  destruct args as [|[| |n] [|v rest]]; try reflexivity. now apply Eq.
Qed.

(** Only the printed names of functions and aliases can still
    intercept an import. No assumption about the encoder or the
    runtime's answers enters this equivalence. *)
Theorem residual : covered md = scan md (unshadowed md).
Proof. apply copies. intros n C. exact (proj2 (copy n C)). Qed.

Theorem spelling_only : covered md = SelectGetterAlias.spellings md.
Proof. apply (copies (SelectGetterAlias.spelling md)). intros n C. exact (proj1 (copy n C)). Qed.
End File.

Import IRNotation.
(** The table lists the imported atom but no row for the integer.
    Both files pass validation and encoding. In each case the integer
    defines the label that the copy of the atom would call. *)
Definition imports_one := Table (fun _ => []) [Row (TAtom "1") None [0%nat] (Function 4096)]
  (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 16.
Definition inert := Helpers (fun _ _ => None) (fun _ _ => None).
Definition hidden := mkFunc (TInt 1) (TAtom "local") RVoid [] [ir_blk{ @"start": => ret void }].
Definition inputs_ok md :=
  match candidate imports_one inert 0 md, valid md, Amd64Compiled.force_pieces (Regs.module_code_allocated md) with
  | Some _, Some true, Some os => match Encode.encode_lines false (Amd64AuditCompiler.output_lines os) with
    | inl _ => forallb (fun a => match a with IFunc f => negb (setjmp_func f) | _ => true end) md
    | _ => false end
  | _,_,_ => false end.

Definition intercepted it := let md := [IFunc fetch;it] in
  inputs_ok md = true /\ covered md = false /\ probe md = [(GetExternal (TAtom "1"),false,false)].

Example collisions : intercepted (IFunc hidden) /\
  intercepted (IAlias (TInt 1) (TAtom "weak") (TAtom "fetch")).
Proof. vm_compute. repeat split. Qed.

Example alone_succeeds : inputs_ok [IFunc fetch] = true /\ covered [IFunc fetch] = true /\
  probe [IFunc fetch] = [(GetExternal (TAtom "1"),true,true)].
Proof. vm_compute. repeat split. Qed.
