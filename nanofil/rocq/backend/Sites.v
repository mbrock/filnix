(** A function pointer can name any registered target. We check the
    compiled destinations and the saved return address at each site
    so the caller can resume in the right file. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File Gimso SelectRuntime
  SelectTerms SelectDriver SelectImport SelectIndirectLink SelectCrossEdge FunctionImage ImageViews.
From Backend Require ImageEnvironment ImageRows ImageRegistry Ownership NextChoice DirectManifest
  Joint Hit SelectDynamicForm SelectFamilies SelectImportLane SelectReservation ImageFold BufferEntry SameFileVariadic.
From Backend Require Import Inventory.
From Backend Require Room FixedActivation OutsideRow.
Import ListNotations.
Local Open Scope Z_scope.
Section Sites.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable marks : id -> bool.
Variable T : ImageEnvironment.table.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Variable names : list name.
Variable i : id.
Let A := files i.
Definition edge_ok (pair : name * id) := let '(n,j) := pair in
  match owner n,find_fn (env A) n with
  | Some k,None => if Fin.eq_dec k j then Joint.edge raw V providers marks i j else true
  | _,_ => true end.
Definition remote j q := let x := address_of (addr (files j)) q in
  NextChoice.at_pc locate x j q && match line_at (addr A) x with None => true | _ => false end.
Definition implementation j f := let B := files j in let n := fn_name f in
  match Abi.public_object f, fast_object (at_file V i) n with
  | Some (FastAndGeneric t _ _ _), Some (tag,x) =>
    match label_pc (code B) (impl_symbol t (name_text n)), line_at (addr B) x with
    | Some p, Some r => (tag =? t) && (x =? address_of (addr B) p) && Nat.eqb r p
    | _,_ => false end
  | _,_ => false end.
Lemma headers j f b q : implementation j f = true ->
  (forall u m, represents_memory (at_file V i) u m -> Amd64Step.accessible Amd64Word.S64 (b+8) u = true /\
    word_at u (b+8) = address_of (addr (files j)) q) -> FixedActivation.headers (at_file V i) (files j) f b q.
Proof.
  intros H Word. split; [exact Word|]. intro Fixed. unfold implementation in H.
  destruct (Abi.public_object f) as [[t need ws res|]|] eqn:Obj; try discriminate.
  destruct (fast_object _ _) as [[tag x]|] eqn:Fast; [|discriminate].
  destruct (label_pc _ _) as [p|] eqn:At; [|discriminate].
  destruct (line_at _ _) as [r|] eqn:Line; [|discriminate].
  rewrite !andb_true_iff,!Z.eqb_eq,Nat.eqb_eq in H. destruct H as [[-> ->] ->].
  exists t,need,ws,res,p. auto.
Qed.
Definition destination j f n d args tag :=
  match fast_object (at_file V i) n with
  | None => false
  | Some (t,x) => if negb (tag =? Abi.never_signature) && (tag =? t) then
      match locate x with
      | Some (_,q) => (x =? address_of (addr (files j)) q) && remote j q
      | None => false end
    else negb (variadic_func f) && BufferEntry.check f (mkCallSite n d n args [] JRetVoid) &&
      Room.fits (program (files j)) f args && implementation j f &&
      match BufferEntry.label f with
      | Some l => match label_pc (code (files j)) l with Some q => remote j q | None => false end
      | None => false end
  end.
(** A caller can receive a pointer to a function in its own file
    without ever copying its address. Check the registered entry even
    when the call does not cross a file boundary. A compiled function
    always has a public object because [Abi.lower_function] requires
    [Abi.public_object] to succeed before it returns a plan. *)
Definition same_file f := match Abi.public_object f with
  | Some (FastAndGeneric _ _ _ _) => implementation i f
  | Some (GenericOnly _ _ _) => match fast_object (at_file V i) (fn_name f) with
    | None => true | Some _ => false end
  | None => false end.
Definition row d args tag n := match owner n with
  | None => true
  | Some j => match find_fn (env (files j)) n with
    | Some (Semantics.Defined f) => name_eqb (fn_name f) n && negb (is_free_name n) &&
      SelectDynamicForm.local_path (program (files j)) tag args (Abi.result_ret d) (IFunc f) &&
      (if Fin.eq_dec i j then same_file f else Joint.edge raw V providers marks i j && destination j f n d args tag)
    | _ => false end end.
Definition returns os x off := match nth_error (emitted x) off with
  | None => false
  | Some l => if (if ImageFold.line_dec l fast_line then true else if ImageFold.line_dec l generic_line then true else false)
    then NextChoice.unique files locate i (S (start os x + off)) else true end.
Definition site_ok os x := SelectFamilies.fam_dynamic_for true (program A) x &&
  forallb edge_ok providers && forallb (returns os x) (seq 0 (List.length (emitted x))) &&
  match SelectDriver.action x with
  | Instruction _ _ _ op => match SelectDynamicForm.decode op with
    | Some (_,out,_,tag,args,_,_,_,_) => let d := SelectImportLane.binding_of (context x) out in
      match Abi.call_signature d args with
      | Some actual => (actual =? tag) && (SelectReservation.reservation (Abi.fast_args args) <=? SelectRep.stack_slack - 16) &&
        OutsideRow.misses (at_file V i) T d args && Hit.check files owner V locate i true names d args &&
        forallb (row d args tag) names
      | None => false end
    | None => false end
  | _ => false end.
Definition distinct r := forallb (fun s => negb (ptr_addr (ImageEnvironment.pointer r) =? ptr_addr (ImageEnvironment.pointer s)) ||
  name_eqb (ImageEnvironment.key r) (ImageEnvironment.key s)) (ImageEnvironment.functions T).
Definition check os x := site_ok os x && forallb (assigned raw V providers i) (ImageEnvironment.functions T) &&
  forallb distinct (ImageEnvironment.functions T).
Lemma covered os x : I.coherent T = true -> env A = I.image_env T (Ownership.number count i) (program A) ->
  check os x = true -> coverage raw V providers T i (map I.key (I.functions T)).
Proof.
  intros Good Env H. apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ Rows].
  now apply ownership_split.
Qed.
(** When the loader registers only named functions, every accepted
    pointer has a name among the checked destinations. *)
Corollary covered_empty os x : I.coherent T = true -> env A = I.image_env T (Ownership.number count i) (program A) ->
  check os x = true -> I.opaque_rows T = [] ->
  forall b cap, function_check_res (env A) (mkPtr b cap) = Some ok ->
  named_coverage raw V providers T i (map I.key (I.functions T)) b cap.
Proof.
  intros Good Env H. apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ Rows].
  now apply ownership_empty.
Qed.
Lemma omitted os x r k : In r (I.functions T) -> I.provider r = Some k -> owner (I.key r) = None -> check os x = false.
Proof.
  intros Member Recorded Missing. destruct (check os x) eqn:H; [|reflexivity].
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ Rows].
  apply forallb_forall with (x:=r) in Rows; [|exact Member].
  rewrite (dropped raw V providers i r k Recorded Missing) in Rows. discriminate.
Qed.
Lemma saved os x off l : site_ok os x = true -> nth_error (emitted x) off = Some l ->
  l = fast_line \/ l = generic_line -> unique_line files locate i (S (start os x + off)).
Proof.
  intros H At Kind. apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ All].
  apply forallb_forall with (x:=off) in All.
  - unfold returns in All. rewrite At in All. apply NextChoice.single.
    destruct (ImageFold.line_dec l fast_line), (ImageFold.line_dec l generic_line); intuition.
  - apply in_seq. split; [apply Nat.le_0_l|]. apply nth_error_Some. congruence.
Qed.
Lemma disjoint os x units relocate : check os x = true ->
  SameFileVariadic.selected files units relocate V i x = false.
Proof.
  unfold check,site_ok,SameFileVariadic.selected. intro H.
  do 2 apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [_ H].
  destruct (SelectDriver.action x) eqn:Act; try discriminate.
  match type of H with context [SelectDynamicForm.decode ?op] =>
    destruct (SelectDynamicForm.decode op) as [[[[[[[[[idx out] p] tag] args] size] cells] need] results]|] eqn:Dec end;
    [|discriminate].
  apply SelectDynamicForm.decode_spec in Dec as [-> _]. reflexivity.
Qed.
End Sites.
Definition full {count} raw V providers locate marks T (i : Fin.t count) :=
  check raw V providers locate marks T (map ImageEnvironment.key (ImageEnvironment.functions T)) i.
