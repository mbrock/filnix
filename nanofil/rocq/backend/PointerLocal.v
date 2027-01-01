(** When the caller owns the target, the image lookup and the local declaration must agree. The checked row
    supplies the facts needed to enter that function. *)

From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Amd64Procedure Amd64ProcedureLoop Amd64File SelectRuntime SelectCrossEdge
  FunctionImage ImageViews SelectDriver SelectImport ObjectWords Gimso.
From Backend Require DirectManifest NextChoice ImageEnvironment BufferEntry Sites ImageWords
  SelectDynamicForm SelectGenericPosition.
Local Open Scope Z_scope.
Lemma direct md n g : find_direct n md = Some (Semantics.Defined g) -> fn_name g = n.
Proof.
  induction md as [|item md IH]; [discriminate|]. destruct item; cbn [find_direct];
    try (now apply IH); destruct (name_eqb _ _) eqn:E; try (now apply IH); try discriminate.
  injection 1 as ->. now apply term_eqb_eq.
Qed.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable V : @views count.
Variable providers : list (name * id).
Variable marks : id -> bool.
Variable T : ImageEnvironment.table.
Variable ptr : id -> list (list (list line)) -> plan_item -> bool.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Variable i : id.
Let A := files i.
Let md := program A.
(** The loader fixes the object words for this instruction. Only a
    variadic call with enough arguments can read the private slot. *)
Definition private n g (args:list arg) :=
  variadic_func g = true -> (List.length (fn_params g) <= List.length args <= 32)%nat ->
  exists slot, linked_word (rt A) (impl_symbol 0 (name_text n) ++ ".body")%string 0 = Some slot /\
    body (shared_world V) md (addr A) n g slot.
Definition loaded x :=
  (forall b fast generic tag, ImageWords.needs raw V providers T i x b fast generic tag ->
    header (shared_world V) b fast generic tag) /\
  forall ord eb off op idx out p sig args size cells need results n b g,
    action x = Instruction ord eb off op ->
    SelectDynamicForm.decode op = Some (idx,out,p,sig,args,size,cells,need,results) ->
    ImageEnvironment.lower T n = Some b -> owner n = Some i ->
    find_fn (env A) n = Some (Semantics.Defined g) -> private n g args.
Lemma legacy os x : ImageWords.checked raw locate V providers marks T ptr i os x ->
  ImageWords.targets raw locate V providers marks T ptr -> loaded x.
Proof. intros Check [Headers Bodies]. exact (conj (Headers i os x Check) (Bodies i os x Check)). Qed.

Definition entries n b g sig D := let w := active_world V i D in
  ((exists tag need ws res p, Abi.public_object g = Some (FastAndGeneric tag need ws res) /\
    label_pc (code A) (impl_symbol tag (name_text n)) = Some p /\ fast_object w n = Some (tag,address_of (addr A) p) /\
    (tag <> sig -> exists q, label_pc (code A) (".L" ++ name_text n ++ "..generic")%string = Some q /\
      header w b (Some (address_of (addr A) p)) (address_of (addr A) q) tag)) \/
   (exists need ws res q, Abi.public_object g = Some (GenericOnly need ws res) /\ 0 < sig /\
     fast_object w n = None /\ label_pc (code A) (impl_symbol 0 (name_text n)) = Some q /\
     generic_header w b (address_of (addr A) q))).
Lemma resolve_by x d args sig n b g D :
  built A -> loaded x -> Sites.row raw V providers locate marks i d args sig n = true ->
  ImageEnvironment.lower T n = Some b -> owner n = Some i -> find_fn (env A) n = Some (Semantics.Defined g) ->
  find_direct n md = Some (Semantics.Defined g) /\
  SelectDynamicForm.path_facts md sig args (Abi.result_ret d) n g /\ entries n b g sig D.
Proof.
  intros (_ & _ & (out & Built & Code & Unique) & Env) [Load _] Row Low Own Find.
  unfold Sites.row in Row. fold owner files in Row. rewrite Own in Row. fold A in Row. rewrite Find in Row.
  destruct (Fin.eq_dec i i); [|contradiction]. rewrite !andb_true_iff in Row.
  destruct Row as [[[Name _] Path] Reg]. apply term_eqb_eq in Name.
  assert (Direct : find_direct n md = Some (Semantics.Defined g)).
  { pose proof Find as H. unfold find_fn in H. rewrite (proj1 (environment_base _ _ _ Env)) in H. fold md in H.
    destruct (find_direct n md) eqn:Dir; [exact H|]. destruct (find_alias n md) as [t|]; [|discriminate].
    change (find_direct t md = Some (Semantics.Defined g)) in H. pose proof (direct _ _ _ H). congruence. }
  split; [exact Direct|]. pose proof (SelectDynamicForm.path_spec _ _ _ _ _ _ Path Direct) as Facts. split; [exact Facts|].
  unfold Sites.same_file in Reg. rewrite Name in Reg. rewrite Code in Unique.
  destruct Facts as [(need & ws & res & Obj & Pos & _ & Test & _)|(tag & need & ws & res & pl & Obj & _ & Branch)].
  - right. rewrite Obj in Reg. destruct (fast_object _ _) eqn:Fast; [discriminate|].
    destruct (SelectGenericPosition.variadic_position out md n g need ws res Built Unique Test Direct Obj) as [_ [q [Pc _]]].
    rewrite <- Code in Pc. exists need,ws,res,q. split; [exact Obj|]. split; [exact Pos|]. split; [reflexivity|].
    split; [exact Pc|]. apply (Load b None (address_of (addr A) q) 0).
    exists i,n,g,(impl_symbol 0 (name_text n)),q. unfold BufferEntry.label. rewrite Obj,Name. auto 10.
  - left. rewrite Obj in Reg. unfold Sites.implementation in Reg. rewrite Obj,Name in Reg.
    destruct (fast_object _ _) as [[t a]|] eqn:Fast; [|discriminate].
    destruct (label_pc _ _) as [p|] eqn:Pc; [|discriminate].
    destruct (line_at _ _) as [r|]; [|discriminate]. rewrite !andb_true_iff,!Z.eqb_eq in Reg. destruct Reg as [[-> ->] _].
    exists tag,need,ws,res,p. split; [exact Obj|]. split; [exact Pc|]. split; [reflexivity|]. intro Diff.
    rewrite (proj2 (Z.eqb_neq _ _) Diff) in Branch. destruct Branch as (rc & _ & _ & Test & _).
    destruct (SelectGenericPosition.position out md n g tag need ws res Built Unique Test Direct Obj) as [_ [q [At _]]].
    rewrite <- Code in At. exists q. split; [exact At|].
    apply (Load b (Some (address_of (addr A) p)) (address_of (addr A) q) tag).
    exists i,n,g,(".L" ++ name_text n ++ "..generic")%string,q.
    unfold BufferEntry.label,ImageWords.entry. rewrite Obj,Name. fold files A. rewrite Pc. auto 10.
Qed.
Definition resolve os x d args sig n b g D (Good:built A)
    (Check:ImageWords.checked raw locate V providers marks T ptr i os x)
    (Load:ImageWords.targets raw locate V providers marks T ptr) :=
  resolve_by x d args sig n b g D Good (legacy os x Check Load).
End Image.
