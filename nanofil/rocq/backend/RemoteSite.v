(** The caller checks its signature and return addresses before it
    chooses a destination. Changing the provider test must preserve
    these facts for both entries of the call. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Layout SelectDriver SelectRuntime SelectCrossEdge
  SelectImport SelectIndirectLink FunctionImage ImageViews Inventory.
From Backend Require ImageEnvironment Sites NextChoice DirectManifest SelectFamilies SelectDynamicForm
  SelectImportLane SelectReservation SelectRep Hit OutsideRow ImageFold Indirect.
Local Open Scope Z_scope.
Section Image.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable marks : id -> bool.
Variable T : ImageEnvironment.table.
Variable i : id.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let names := map ImageEnvironment.key (ImageEnvironment.functions T).
Variable row : call_result -> list arg -> Z -> name -> bool.
(** The adapter checker rejects a matching outside tag. A caller with
    a separate service grant can check its outside entries differently
    without changing the inventory or the saved return addresses. *)
Section By.
Variable outside : call_result -> list arg -> bool.
Definition check_by os x :=
  SelectFamilies.fam_dynamic_for true (program (files i)) x &&
  forallb (Sites.edge_ok raw V providers marks i) providers &&
  forallb (Sites.returns raw V providers locate i os x) (seq 0 (List.length (emitted x))) &&
  match SelectDriver.action x with
  | Instruction _ _ _ op => match SelectDynamicForm.decode op with
    | Some (_,out,_,tag,args,_,_,_,_) => let d := SelectImportLane.binding_of (context x) out in
      match Abi.call_signature d args with
      | Some actual => (actual =? tag) && (SelectReservation.reservation (Abi.fast_args args) <=? SelectRep.stack_slack - 16) &&
        outside d args && Hit.check files owner V locate i true names d args &&
        forallb (row d args tag) names
      | None => false end
    | None => false end
  | _ => false end && forallb (assigned raw V providers i) (ImageEnvironment.functions T) && forallb (Sites.distinct T) (ImageEnvironment.functions T).
Lemma distinct_by os x : check_by os x = true -> forallb (Sites.distinct T) (ImageEnvironment.functions T) = true.
Proof. unfold check_by. now rewrite andb_true_iff; intros [_ H]. Qed.
Lemma inventory_by os x : Indirect.registry raw V providers T -> check_by os x = true ->
  SelectFamilies.fam_dynamic_for true (program (files i)) x = true /\
  forallb (Sites.edge_ok raw V providers marks i) providers = true /\
  coverage raw V providers T i names /\ forallb (Sites.distinct T) (ImageEnvironment.functions T) = true.
Proof.
  intros [Good Env] Test. unfold check_by in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[[[[Family Edges] _] _] Rows] Unique].
  exact (conj Family (conj Edges (conj (ownership_split raw V providers T i Good (Env i) Rows) Unique))).
Qed.
Lemma saved_by os x off l : check_by os x = true -> nth_error (emitted x) off = Some l ->
  l = fast_line \/ l = generic_line -> unique_line files locate i (S (start os x + off)).
Proof.
  intros Test At Kind. unfold check_by in Test. do 3 apply andb_true_iff in Test as [Test _].
  apply andb_true_iff in Test as [_ All]. apply forallb_forall with (x:=off) in All.
  - unfold Sites.returns in All. rewrite At in All. apply NextChoice.single.
    destruct (ImageFold.line_dec l fast_line), (ImageFold.line_dec l generic_line); intuition.
  - apply in_seq. split; [apply Nat.le_0_l|]. apply nth_error_Some. congruence.
Qed.
Lemma decoded_by os x ord eb pos op idx out p sig args size cells need results d :
  check_by os x = true -> SelectDriver.action x = Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,out,p,sig,args,size,cells,need,results) ->
  d = SelectImportLane.binding_of (context x) out ->
  Abi.call_signature d args = Some sig /\
  SelectReservation.reservation (Abi.fast_args args) <= SelectRep.stack_slack - 16 /\
  outside d args = true /\ Hit.check files owner V locate i true names d args = true /\
  forallb (row d args sig) names = true.
Proof.
  intros Test Act Dec Binding. unfold check_by in Test. do 2 apply andb_true_iff in Test as [Test _].
  apply andb_true_iff in Test as [_ Test]. rewrite Act,Dec,<- Binding in Test.
  destruct (Abi.call_signature _ _) as [actual|]; [|discriminate].
  rewrite !andb_true_iff,Z.eqb_eq,Z.leb_le in Test. destruct Test as [[[[-> Room] Outside] Hits] Rows]. auto 6.
Qed.
End By.
Definition check := check_by (OutsideRow.misses (at_file V i) T).
Definition inventory := inventory_by (OutsideRow.misses (at_file V i) T).
Definition saved := saved_by (OutsideRow.misses (at_file V i) T).
Definition decoded := decoded_by (OutsideRow.misses (at_file V i) T).
End Image.
Lemma original {count} raw V providers locate marks T (i : Fin.t count) os x :
  Sites.full raw V providers locate marks T i os x =
  check raw V providers locate marks T i (Sites.row raw V providers locate marks i) os x.
Proof. reflexivity. Qed.
