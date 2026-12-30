(** An assembly label alone cannot tell the IR interpreter which body
    to run. We build the machine's import table and the interpreter's
    lookup from the same list of providers. The first matching name
    selects the provider in both tables. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Flow Amd64ProcedureLoop Amd64File Gimso SelectTerms
  SelectRuntime SelectImport SelectCrossEdge FunctionImage ImageViews SelectCrossEntry.
From Backend Require Resolution ImageBuild Ownership LinkedIR LinkedRows SelectPacket PacketRoot SelectReturn.
From Backend Require DirectPolicy.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition class_dec (a b:class) : {a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition ret_dec (a b:ret_type) : {a=b}+{a<>b}.
Proof. decide equality; [apply class_dec|apply list_eq_dec; apply class_dec]. Defined.
Definition abi f d args := (if ret_dec (fn_ret f) (Abi.result_ret d) then true else false) &&
  (if list_eq_dec class_dec (map fst (fn_params f)) (map SelectPacket.arg_class args) then true else false).
Lemma public_same x y n : impl_symbol x n = impl_symbol y n ->
  entry_symbol (Plan.SigNumber x) n = entry_symbol (Plan.SigNumber y) n.
Proof. unfold impl_symbol,entry_symbol. cbn [append]. injection 1 as E. now rewrite E. Qed.
Section DirectManifest.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Let fast := fast_object (shared_world V).
Definition owner n := option_map snd (find (fun r => name_eqb n (fst r)) providers).
Definition binding_at n := match owner n,fast n with
  | Some j,Some (sig,_) => let g := env (raw j) in match find_fn g n with
    | Some (Semantics.Defined f) => Some (Binding (impl_symbol sig (name_text n)) f g)
    | _ => None end
  | _,_ => None end.
Definition lookup : LinkedIR.links := fun ge n => match find_fn ge n with
  | Some _ => None | None => option_map (fun b => (environment b,callee b)) (binding_at n) end.
Definition imports_at i n := match find_fn (env (raw i)) n with Some _ => None | None => binding_at n end.
Definition image i := let A := raw i in File (program A) (code A) (rt A) (addr A) (env A) (imports_at i).
Definition export i j sig n := let s := entry_symbol (Plan.SigNumber sig) (name_text n) in
  let t := impl_symbol sig (name_text n) in let ls := code (raw j) in
  negb (Fin.eqb i j) && Nat.eqb (units i) (units j) && Resolution.has ls (Dir (DGlobl (LSym s))) &&
  Resolution.has ls (Dir (DSet (LSym s) (ELit (LSym t)))) &&
  match label_pc ls t with Some _ => true | None => false end.
Definition row i n d args := let A := raw i in match fast n,find_direct n (program A),find_alias n (program A) with
  | Some (sig,_),None,None => match owner n,imports_at i n with
    | Some j,Some b => external_target (env A) n && negb (is_free_name n) && name_eqb (fn_name (callee b)) n &&
      abi (callee b) d args && export i j sig n
    | _,_ => false end
  | _,_,_ => true end.
Definition test i op := match op with Call d (Global n) args => row i n d args | _ => true end.
Definition scan_by accept i := forallb (fun item => match item with
  | IFunc f => forallb (fun block => forallb (accept i) (b_insts block)) (fn_blocks f)
  | _ => true end) (program (raw i)).
Definition scan := scan_by test.
Definition check := forallb scan (Ownership.enumerate count).
(** A library name has no compiled provider. We check every call to a
    name that does have one, including calls in other functions. *)
Definition provided i op := match op with Call _ (Global n) _ =>
  match owner n with Some _ => test i op | None => true end | _ => true end.
Definition providers_ok := forallb (scan_by provided) (Ownership.enumerate count).
Hypothesis Ok : check = true.
Lemma inspect accept i n f block d args : forallb (scan_by accept) (Ownership.enumerate count) = true ->
  In (IFunc f) (program (raw i)) -> In block (fn_blocks f) ->
  In (Call d (Global n) args) (b_insts block) -> accept i (Call d (Global n) args) = true.
Proof.
  intros Test F B C. pose proof (proj1 (forallb_forall _ _) Test i (Ownership.full _ i)) as H.
  unfold scan_by in H. apply forallb_forall with (x:=IFunc f) in H; [|exact F].
  cbn beta iota in H. apply forallb_forall with (x:=block) in H; [|exact B].
  exact (proj1 (forallb_forall _ _) H _ C).
Qed.
Lemma inspected i n f block d args : In (IFunc f) (program (raw i)) -> In block (fn_blocks f) ->
  In (Call d (Global n) args) (b_insts block) -> row i n d args = true.
Proof. exact (inspect test i n f block d args Ok). Qed.
Lemma row_sound i n d args sig dst : outside_name (program (raw i)) n -> row i n d args = true ->
  fast n = Some (sig,dst) -> exists b j, imports_at i n = Some b /\ find_fn (env (raw i)) n = None /\
  external_target (env (raw i)) n = true /\ is_free_name n = false /\ fn_name (callee b) = n /\
  fn_ret (callee b) = Abi.result_ret d /\ map fst (fn_params (callee b)) = map SelectPacket.arg_class args /\
  symbol_name b = impl_symbol sig (name_text n) /\ environment b = env (raw j) /\
  find_fn (env (raw j)) n = Some (Semantics.Defined (callee b)) /\ export i j sig n = true.
Proof.
  intros (_ & Direct & Alias & _) R Fast.
  unfold row in R. rewrite Fast,Direct,Alias in R. destruct (owner n) as [j|] eqn:J; [|discriminate].
  unfold imports_at,binding_at in R |- *. rewrite J,Fast in R |- *.
  destruct (find_fn (env (raw i)) n) eqn:Src; [discriminate|].
  destruct (find_fn (env (raw j)) n) as [[g|]|] eqn:Dest; try discriminate.
  rewrite !andb_true_iff in R. destruct R as [[[[External Free] Name] Types] Ex].
  apply negb_true_iff in Free. apply term_eqb_eq in Name. unfold abi in Types. apply andb_true_iff in Types as [Ret Params].
  destruct (ret_dec _ _) in Ret; [|discriminate]. destruct (list_eq_dec _ _ _) in Params; [|discriminate].
  eexists. exists j. repeat split; try reflexivity; assumption.
Qed.
Lemma checked_row i n f block d args sig dst : outside_name (program (raw i)) n ->
  In (IFunc f) (program (raw i)) -> In block (fn_blocks f) -> In (Call d (Global n) args) (b_insts block) ->
  fast n = Some (sig,dst) -> exists b j, imports_at i n = Some b /\ find_fn (env (raw i)) n = None /\
  external_target (env (raw i)) n = true /\ is_free_name n = false /\ fn_name (callee b) = n /\
  fn_ret (callee b) = Abi.result_ret d /\ map fst (fn_params (callee b)) = map SelectPacket.arg_class args /\
  symbol_name b = impl_symbol sig (name_text n) /\ environment b = env (raw j) /\
  find_fn (env (raw j)) n = Some (Semantics.Defined (callee b)) /\ export i j sig n = true.
Proof. intros Out F B C. exact (row_sound i n d args sig dst Out (inspected i n f block d args F B C)). Qed.
Lemma owned_row : providers_ok = true -> forall i n f block d args, owner n <> None ->
  In (IFunc f) (program (raw i)) -> In block (fn_blocks f) ->
  In (Call d (Global n) args) (b_insts block) -> row i n d args = true.
Proof.
  intros Test i n f block d args Owned F B C.
  pose proof (inspect provided i n f block d args Test F B C) as R.
  cbn [provided] in R. destruct (owner n); [exact R|contradiction].
Qed.
Lemma owned_rows : providers_ok = true -> forall i D n, owner n <> None ->
  DirectPolicy.rows_for image i (active_world V i D) n.
Proof.
  intros Test i D n Owned f block d args sig dst Out F B C Fast.
  pose proof (owned_row Test i n f block d args Owned F B C) as R.
  destruct (row_sound i n d args sig dst Out R Fast) as (b & j & Row & Missing & External & Free & Name & Ret & Params & Impl & _).
  exists b. exact (conj Row (conj Missing (conj External (conj Free (conj Name (conj Ret (conj Params Impl))))))).
Qed.
Theorem rows i D : DirectPolicy.fast_rows image i (active_world V i D).
Proof.
  intros n f block d args sig dst Out F B C Fast.
  destruct (checked_row i n f block d args sig dst Out F B C Fast)
    as (b & j & Row & Missing & External & Free & Name & Ret & Params & Impl & _).
  exists b. exact (conj Row (conj Missing (conj External (conj Free (conj Name (conj Ret (conj Params Impl))))))).
Qed.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Hypothesis Linked : image_linked image locate units relocate.

(** Each checked import names a file with a strong definition. The
    linker's uniqueness rule makes that file the target of the actual
    transfer, even if several files mention the same weak symbol. *)
Section Routes.
Hypothesis Rows : forall i n f block d args, owner n <> None -> In (IFunc f) (program (raw i)) ->
  In block (fn_blocks f) -> In (Call d (Global n) args) (b_insts block) -> row i n d args = true.
Theorem route_by i D origin site b xs m p u F thread D' name j q :
  direct_ask (active_world V i D) (image i) origin site b xs m p u F thread D' name ->
  overrides image units i name j q -> direct_route lookup (image i) (image j) site b q /\
  find_fn (env (image j)) (site_name site) = Some (Semantics.Defined (callee b)).
Proof.
  intros (Row & Outside & _ & _ & _ & (tag & _ & Public & Impl) & _) Over.
  set (n := site_name site) in *. change (imports_at i n = Some b) in Row.
  assert (Fast : exists sig dst, fast n = Some (sig,dst)).
  { unfold imports_at,binding_at in Row. destruct (find_fn _ _); [discriminate|].
    destruct (owner n); [|discriminate]. destruct (fast n) as [[sig dst]|]; [eauto|discriminate]. }
  destruct Fast as (sig & dst & Fast). destruct (proj1 Outside) as (f & block & d & args & Fn & B & C).
  assert (Owned : owner n <> None).
  { unfold imports_at,binding_at in Row. intro Miss. rewrite Miss in Row. destruct (find_fn _ _); discriminate. }
  destruct (row_sound i n d args sig dst Outside (Rows i n f block d args Owned Fn B C) Fast)
    as (a & k & Found & Missing & _ & _ & _ & _ & _ & Symbol & Env & Def & Ex).
  rewrite Row in Found. injection Found as <-. rewrite Public,(public_same _ _ _ (eq_trans (eq_sym Impl) Symbol)) in Over.
  unfold export in Ex. rewrite !andb_true_iff,negb_true_iff,<-not_true_iff_false,Fin.eqb_eq,Nat.eqb_eq,!Resolution.has_spec in Ex.
  destruct Ex as [[[[Ne Unit] Global] Alias] Label].
  destruct (label_pc (code (raw k)) (impl_symbol sig (name_text n))) as [r|] eqn:At; [|discriminate].
  assert (Other : overrides image units i (entry_symbol (Plan.SigNumber sig) (name_text n)) k r).
  { split; [exact Ne|]. split; [exact Unit|]. split; [exact (proj1 (proj2 (proj2 Over)))|].
    split; [exact Global|]. exists (impl_symbol sig (name_text n)). auto. }
  destruct (proj1 Linked i (entry_symbol (Plan.SigNumber sig) (name_text n))) as
    [(h & z & _ & _ & _ & Unique)|[[No _]|(x & a & key & _ & No & _)]];
    [|exact (False_rect _ (No _ _ Over))|exact (False_rect _ (No _ _ Over))].
  destruct (Unique _ _ Over) as [-> ->]. destruct (Unique _ _ Other) as [-> ->].
  split; [|exact Def]. split.
  - change (lookup (env (raw i)) n = Some (env (raw h),callee b)). unfold lookup,imports_at in *.
    rewrite Missing in Row |- *. now rewrite Row,<-Env.
  - split; [exact Env|]. rewrite Symbol. exact At.
Qed.
End Routes.
Theorem route i D origin site b xs m p u F thread D' name j q :
  direct_ask (active_world V i D) (image i) origin site b xs m p u F thread D' name ->
  overrides image units i name j q -> direct_route lookup (image i) (image j) site b q /\
  find_fn (env (image j)) (site_name site) = Some (Semantics.Defined (callee b)).
Proof. exact (route_by (fun a n f block d args _ => inspected a n f block d args) i D origin site b xs m p u F thread D' name j q). Qed.
Theorem owned_route : providers_ok = true -> forall i D origin, DirectPolicy.routes image units V lookup i D origin.
Proof. intro Test. exact (route_by (owned_row Test)). Qed.
End DirectManifest.

Section Static.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable V : @views count.
Variable providers : list (name * id).
Let files := image raw V providers.
Let L := lookup raw V providers.
Lemma environments : (forall i, built (files i)) -> (forall i, ge_free (env (raw i)) = free_res) ->
  LinkedRows.environments L.
Proof.
  intros Built Free ge n dst f Hit. unfold L,lookup,binding_at in Hit.
  destruct (find_fn ge n); [discriminate|]. destruct (owner providers n) as [j|]; [|discriminate].
  destruct (fast_object _ _) as [[sig x]|]; [|discriminate].
  destruct (find_fn _ _) as [[g|]|]; try discriminate. injection Hit as <- <-.
  exact (conj (Free j) (proj2 (environment_base _ _ _ (proj2 (proj2 (proj2 (Built j))))))).
Qed.
End Static.
