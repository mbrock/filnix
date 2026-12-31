(** An assembly call that looks like a runtime helper can land in
    another compiled file. In that case the destination must be a
    [[getter]] for an object the caller actually uses. We check the
    label, the object's address and the [[capability]] together. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Asm Layout Amd64Flow Amd64ProcedureLoop Amd64File Amd64Checks
  Gimso SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require Abi Plan EmitData LocatedReuse SelectFunctionGet Ownership.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** A direct call names a function. A copy can name either a function
    or data, and the IR environment must supply the matching pointer. *)
Definition use op : list (name * bool) := match op with
  | Call _ (Global n) _ => [(n,true)]
  | Let _ P Copy [Global n] => [(n,false)]
  | _ => [] end.
Definition uses md := flat_map (fun it => match it with
  | IFunc f => flat_map (fun b => flat_map use (b_insts b)) (fn_blocks f)
  | _ => [] end) md.
Definition called md n := exists f b d args, In (IFunc f) md /\ In b (fn_blocks f) /\
  In (Call d (Global n) args) (b_insts b).
Lemma used md n direct : In (n,direct) (uses md) <->
  if direct then called md n else copies_global md n.
Proof.
  unfold uses. rewrite in_flat_map. split.
  - intros (it & I & H). destruct it as [f| | |]; try contradiction.
    apply in_flat_map in H as (b & B & H). apply in_flat_map in H as (op & O & H).
    destruct op; cbn [use] in H; try contradiction;
      repeat match type of H with context [match ?x with _ => _ end] => destruct x; try contradiction end;
      destruct H as [E|[]]; injection E as <- <-; cbn; unfold called,copies_global; eauto 8.
  - destruct direct.
    + intros (f & b & d & args & F & B & O). exists (IFunc f). split; [exact F|].
      apply in_flat_map. exists b. split; [exact B|]. apply in_flat_map. eexists. split; [exact O|now left].
    + intros (f & b & d & F & B & O). exists (IFunc f). split; [exact F|].
      apply in_flat_map. exists b. split; [exact B|]. apply in_flat_map. eexists. split; [exact O|now left].
Qed.

Definition declaration n it := match it with
  | IData k LExternVariadic _ _ => true
  | IData k _ _ _ => negb (name_eqb k n)
  | _ => true end.
Definition external md n (direct : bool) :=
  match find_direct n md, find_alias n md, Abi.getter_target (Abi.module_symbols md) n with
  | None,None,Plan.GetExternal k => name_eqb k n && negb (is_free_name n) &&
      (if direct then forallb (declaration n) md else negb (Validate.data_named md n) &&
        negb (existsb (fun it => Validate.calls_global it n) md))
  | _,_,_ => false end.
Lemma imported_use md n d : In (n,d) (uses md) /\ external md n d = true <->
  if d then outside_name md n else value_only_import md n.
Proof.
  rewrite used. unfold external,outside_name,value_only_import.
  assert (Decl : forallb (declaration n) md = true <->
    forall lk a xs, In (IData n lk a xs) md -> lk = LExternVariadic).
  { rewrite forallb_forall. split.
    - intros All lk a xs I. specialize (All _ I). destruct lk; cbn [declaration] in All;
        try rewrite term_eqb_refl in All; easy.
    - intros All it I. destruct it as [| |k lk a xs|]; try reflexivity.
      destruct (name_eqb k n) eqn:E.
      + apply term_eqb_eq in E. subst k. rewrite (All _ _ _ I). reflexivity.
      + destruct lk; cbn [declaration]; now rewrite ?E. }
  destruct (find_direct n md), (find_alias n md), (Abi.getter_target _ n) eqn:Get;
    destruct d; try solve [intuition discriminate];
    rewrite !andb_true_iff,!negb_true_iff,?Decl;
    match goal with |- context [name_eqb ?k n] =>
      assert (Eq : name_eqb k n = true <-> Plan.GetExternal k = Plan.GetExternal n)
        by (split; [intro E; apply term_eqb_eq in E; now subst|intros [= ->]; apply term_eqb_refl]);
      rewrite Eq; tauto end.
Qed.

Definition pointer ge n b c := match Term.lookup n (ge_globals ge) with
  | Some p => (ptr_addr p =? b) && cap_eqb (ptr_cap p) c | None => false end.
Lemma pointer_ok ge n b c : pointer ge n b c = true <-> Term.lookup n (ge_globals ge) = Some (mkPtr b c).
Proof.
  unfold pointer. destruct (Term.lookup _ _) as [[x k]|]; [|easy].
  cbn [ptr_addr ptr_cap]. rewrite andb_true_iff,Z.eqb_eq. split.
  - intros [-> E]. apply LocatedReuse.equal_cap in E. now subst.
  - intros [= -> ->]. split; [reflexivity|]. destruct c; cbn [cap_eqb];
      now rewrite ?oid_eqb_refl,?term_eqb_refl,?Z.eqb_refl,?special_kind_eqb_eq,?andb_true_iff,?special_kind_eqb_eq.
Qed.

Definition at_address rt s x := match symbol_address rt s with Some y => y =? x | None => false end.
Lemma address_ok rt s x : at_address rt s x = true <-> symbol_address rt s = Some x.
Proof. unfold at_address. destruct (symbol_address _ _); [rewrite Z.eqb_eq; split; congruence|easy]. Qed.

Definition exported n flag it := match it with
  | IData k lk _ _ => match EmitData.linkage_flags lk with
      | Some (tag,fs) => name_eqb k n && term_eqb tag (TAtom "export") && Bool.eqb flag (EmitData.has_readonly fs)
      | None => false end
  | _ => false end.

Section Image.
Context {count : nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (V : @views count) (i : Fin.t count).
Let A := files i.
Let w := at_file V i.

Lemma export_ok j n flag : existsb (exported n flag) (program (files j)) = true <->
  defines_data files j n "export" flag.
Proof.
  rewrite existsb_exists. split.
  - intros (it & I & Test). destruct it as [| |k lk a xs|]; try discriminate.
    unfold exported in Test. destruct (EmitData.linkage_flags lk) as [[tag fs]|] eqn:E; [|discriminate].
    rewrite !andb_true_iff in Test. destruct Test as [[K T] F]. apply term_eqb_eq in K,T.
    apply Bool.eqb_prop in F. subst. now exists lk,a,xs,fs.
  - intros (lk & a & xs & fs & I & E & ->). exists (IData n lk a xs). split; [exact I|].
    unfold exported. now rewrite E,term_eqb_refl,Bool.eqb_reflx.
Qed.

Definition function_at j n (direct : bool) := match function_lower w n with
  | Some b => (direct || pointer (env A) n b (Fn n)) &&
      SelectFunctionGet.function_ok (program (files j)) n && imported w n &&
      at_address (rt (files j)) (function_object_symbol (name_text n)) (b-16)
  | None => false end.
Definition data_at j n := match imported_data w n with
  | Some (g,flag) => let b := payload_base g in
      existsb (exported n flag) (program (files j)) &&
      at_address (rt (files j)) (".LpizlonatedGP_" ++ name_text n) (address g) &&
      at_address (rt (files j)) (data_object_symbol (name_text n)) (b-16) &&
      pointer (env A) n b (object_cap (global_id b) flag)
  | None => false end.

Definition binding j n direct := external (program A) n direct &&
  (function_at j n direct || (negb direct && data_at j n)).
Lemma bound j n : (exists d, In (n,d) (uses (program A)) /\ binding j n d = true) <->
  getter_binding files w i j n.
Proof.
  unfold binding. split.
  - intros (d & I & Test). apply andb_true_iff in Test as [E B].
    pose proof (proj1 (imported_use _ _ d) (conj I E)) as Use.
    apply orb_true_iff in B as [F|D].
    + unfold function_at in F. destruct (function_lower _ _) as [b|] eqn:Lower; [|discriminate].
      rewrite !andb_true_iff,address_ok,orb_true_iff,pointer_ok in F.
      destruct F as [[[Kind Ok] Import] Addr]. left. exists b. split; [|auto].
      destruct d; [now left|]. right. split; [exact Use|]. now destruct Kind as [Bad|Ptr].
    + destruct d; [discriminate|]. cbn [negb andb] in D. unfold data_at in D.
      destruct (imported_data _ _) as [[g flag]|] eqn:At; [|discriminate].
      cbn zeta in D. rewrite !andb_true_iff,export_ok,!address_ok,pointer_ok in D.
      right. exists g. split; [exact Use|]. exists flag. tauto.
  - intros [(b & Kind & Ok & Import & Lower & Addr)|(g & Use & flag & Def & At & GP & Obj & Ptr)].
    + destruct Kind as [Call|[Copy Ptr]].
      * destruct (proj2 (imported_use (program A) n true) Call) as [I E]. exists true. split; [exact I|].
        unfold function_at. rewrite E,Lower. cbn [andb orb]. apply orb_true_iff. left.
        rewrite !andb_true_iff,address_ok. auto.
      * destruct (proj2 (imported_use (program A) n false) Copy) as [I E]. exists false. split; [exact I|].
        unfold function_at. rewrite E,Lower. cbn [andb orb]. apply orb_true_iff. left.
        rewrite !andb_true_iff,address_ok,pointer_ok. auto.
    + destruct (proj2 (imported_use (program A) n false) Use) as [I E]. exists false. split; [exact I|].
      rewrite E. cbn [andb negb]. apply orb_true_iff. right. unfold data_at. rewrite At.
      cbn zeta. rewrite !andb_true_iff,export_ok,!address_ok,pointer_ok. auto.
Qed.

(** Check the assembly spelling before trying a binding. Distinct IR
    names can have the same spelling, so we try every matching use. *)
Definition target s j q := if Fin.eq_dec i j then false else
  match label_pc (code (files j)) s with
  | Some p => Nat.eqb p q && existsb (fun '(n,d) =>
      if String.eqb s (getter_symbol (name_text n)) then binding j n d else false) (uses (program A))
  | None => false end.
Definition check_line l := match local_call (code A) l, helper_form l with
  | None, Ins op None [OPlt (LSym s)] => if String.eqb op "call" then match symbol_address (rt A) s with
      | Some x => match locate x with Some (j,q) => target s j q | None => true end
      | None => true end else true
  | _,_ => true end.

Lemma services : forallb check_line (code A) = true <-> services_at files locate V i.
Proof.
  rewrite forallb_forall. split.
  - intros All l s B Member Local Form. specialize (All l Member). unfold check_line in All.
    unfold B in Local |- *. fold A in Local |- *. rewrite Local,Form in All. cbn [ins0 plt] in All.
    rewrite String.eqb_refl in All.
    destruct (symbol_address (rt A) s) as [x|] eqn:X; [|left; intros z Bad; discriminate].
    destruct (locate x) as [[j q]|] eqn:Y; [|left; intros z Eq; injection Eq as <-; exact Y].
    unfold target in All. destruct (Fin.eq_dec i j) as [Eq|Ne]; [discriminate|].
    destruct (label_pc _ _) as [p|] eqn:Label; [|discriminate].
    rewrite andb_true_iff,Nat.eqb_eq,existsb_exists in All. destruct All as [-> [[n d] [I Test]]].
    destruct (String.eqb _ _) eqn:Name in Test; [|discriminate]. apply String.eqb_eq in Name. subst s.
    right. exists j,q,n. split; [reflexivity|]. split; [split; [assumption|split; [assumption|now exists x]]|].
    apply bound. now exists d.
  - intros Services l I. unfold check_line. destruct (local_call _ _) eqn:Local; [reflexivity|].
    destruct (helper_form l) as [| |op [suffix|] [|arg [|arg' rest]]|] eqn:Form; try reflexivity.
    all: destruct arg; try reflexivity; destruct s as [|s]; try reflexivity.
    destruct (String.eqb op "call") eqn:Call; [|reflexivity]. apply String.eqb_eq in Call. subst op.
    specialize (Services l s I Local Form). unfold A.
    destruct (symbol_address (rt (files i)) s) as [x|] eqn:X; [|reflexivity].
    destruct (locate x) as [[j q]|] eqn:Y; [|reflexivity].
    destruct Services as [Away|(k & p & n & -> & (Ne & Label & z & Z & Hit) & Bind)].
    + rewrite (Away x eq_refl) in Y. discriminate.
    + rewrite X in Z. injection Z as <-. rewrite Y in Hit. injection Hit as <- <-.
      unfold target. destruct (Fin.eq_dec i j); [contradiction|]. rewrite Label,Nat.eqb_refl.
      apply bound in Bind as (d & Member & Test). apply existsb_exists. exists (n,d).
      split; [exact Member|]. now rewrite String.eqb_refl.
Qed.
End Image.

Definition check {count} (files : Fin.t count -> file) locate V :=
  forallb (fun i => forallb (check_line files locate V i) (code (files i))) (Ownership.enumerate count).
Theorem exact_check {count} (files : Fin.t count -> file) locate V :
  check files locate V = true <-> direct_services files locate V.
Proof.
  unfold check. rewrite forallb_forall. split.
  - intros All i. apply services. apply All,Ownership.full.
  - intros All i _. apply services,All.
Qed.
