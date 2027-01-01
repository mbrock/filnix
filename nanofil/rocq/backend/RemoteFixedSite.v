(** We check the fixed providers once for each selected dispatch.
    The linked call identifies a provider by name. The adapter word
    then ties that provider to the file the machine entered. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled Gimso SelectTerms SelectRuntime
  SelectCrossEdge FunctionImage ImageViews ImageExtended SelectDriver SelectIndirectLink.
From Backend Require DirectManifest NextChoice Joint JointFamilies JointInvariant PointerPlan RawPlan
  SelectDynamicForm RemoteFixedRow RemoteVariadic RemoteFixed RemoteConsumer GenericMiss UniqueCheck
  LibraryOffer DirectEntry Ownership Indirect LinkedRows PointerBinding BufferedOrigin Push PushPlan SharedExit.
Import ListNotations.
Local Open Scope Z_scope.
Section Image.
Context {extra : list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable read : Z -> option Z.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.

(** A linked miss needs a registered pointer and no local definition.
    A variadic provider still owes its own check and handler. *)
Definition provider i args (pair : name * id) := let '(n,k) := pair in
  match function_lower (at_file V i) n, find_fn (env (files i)) n, find_fn (env (files k)) n with
  | Some b, None, Some (Semantics.Defined f) => if variadic_func f then true else
      RemoteFixedRow.row raw V providers read i k args f &&
      match read (b+8) with
      | Some x => match locate x with Some (j,_) => if Fin.eq_dec j k then true else false | None => false end
      | None => false end
  | _,_,_ => true end.

Definition site i x := match action x with
  | Instruction _ _ _ op => match SelectDynamicForm.decode op with
    | Some (_,_,_,_,args,_,_,_,_) => forallb (provider i args) providers
    | None => false end
  | _ => false end.
Definition check (ptr : JointInvariant.test count) i := let md := program (files i) in
  match force_pieces (module_code_allocated md) with
  | Some os => forallb (fun x => negb (ptr i os x) || site i x) (items md)
  | None => false end.

Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable arms : JointFamilies.tests count.
Let ptr := JointFamilies.ptr arms.
Let local := JointFamilies.local arms.
Hypothesis Local : PointerPlan.named_only local.
Hypothesis Pass : Joint.checked_with raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) local = true.

(** Lowering may fuse the raw call with its pointer check. Decoding
    the selected instruction recovers the same arguments in either case. *)
Lemma decoded i g b r tmp args : check ptr i = true ->
  In (IFunc g) (program (files i)) -> In b (fn_blocks g) -> In (RawCall r (Tmp tmp) args) (b_insts b) ->
  forallb (provider i args) providers = true.
Proof.
  intros Rows Member Block Raw.
  destruct (PointerPlan.checked raw units V providers locate relocate library provide marks ptr local Local Pass
    _ _ _ _ _ _ Member Block Raw) as (os & x & ord & eb & off & idx & p & sig & rt & ch & size & cells & need & out & On & Build & Here & _ & Act).
  unfold check in Rows. cbv zeta in Rows. fold owner files in Build,Here. rewrite Build in Rows.
  apply forallb_forall with (x:=x) in Rows; [|exact Here]. rewrite On in Rows. cbn [negb orb] in Rows.
  unfold site in Rows. rewrite Act in Rows.
  match type of Rows with context [SelectDynamicForm.decode ?op] =>
    destruct (SelectDynamicForm.decode op) as [[[[[[[[[a dest] v] tag] actual] sz] cs] nd] res]|] eqn:Dec end; [|discriminate].
  apply SelectDynamicForm.decode_spec in Dec as [Eq _]. unfold RawPlan.dispatch,SelectDynamicForm.dispatch in Eq.
  injection Eq. intros; subst.
  match goal with E : Abi.fast_args _ = Abi.fast_args _ |- _ => apply PointerPlan.injective in E; subst end.
  exact Rows.
Qed.

(** Two files could have equal environments. The loader and the
    machine must agree on the file that owns the address, too. *)
Lemma chosen i p u j q D c how d a s cfg F :
  check ptr i = true -> RemoteVariadic.stable V read i ->
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a s cfg F ->
  RemoteFixedRow.row raw V providers read i j (site_args s) (call_function a) = true.
Proof.
  intros Check Stable (_ & _ & Route & _ & _ & xs & f & label & sig & thread & _ & _ & _ &
    (g & b & tmp & Member & Block & Raw) & _ & Lower & Rep & _ & _ & Bound & _ & _ & Link & _ & _ & _ & _ & _ & -> & _).
  cbn [call_function]. destruct (variadic_func f) eqn:Var; [unfold RemoteFixedRow.row; now rewrite Var|].
  pose proof (decoded _ _ _ _ _ _ Check Member Block Raw) as Rows.
  set (n := site_name s) in *. unfold L,NextChoice.links in Link.
  destruct (find_fn (env (files i)) n) eqn:Absent; [discriminate|].
  destruct (owner n) as [k|] eqn:Own; [|discriminate].
  destruct (find_fn (env (files k)) n) as [[h|]|] eqn:Find; try discriminate. injection Link as _ Eq. subst h.
  assert (MemberRow : In (n,k) providers).
  { unfold owner,DirectManifest.owner in Own. destruct (find _ _) as [[m z]|] eqn:H; [|discriminate].
    apply find_some in H as [InRow Name]. cbn in Name,Own. apply term_eqb_eq in Name. injection Own as <-. now subst. }
  apply forallb_forall with (x:=(n,k)) in Rows; [|exact MemberRow].
  change (function_lower (at_file V i) n = Some (get_reg S64 RSI u)) in Lower.
  unfold provider in Rows. rewrite Absent,Find,Var,Lower in Rows. apply andb_true_iff in Rows as [Row At].
  destruct (read _) as [x|] eqn:Read; [|discriminate].
  destruct (Stable _ _ Read u _ Rep) as [_ Word].
  destruct (UniqueCheck.named_or_indirect files locate relocate i _ _ _ _ Route) as [(ad & Dec & Go)|(nm & z & Bad & _)]; [|discriminate].
  assert (Decode : file_decode (code (files i)) generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
  rewrite Decode in Dec. injection Dec as <-.
  change (locate (word_at u (wrap S64 (get_reg S64 RSI u + 8))) = Some (j,q)) in Go.
  pose proof (get_reg_range S64 RSI u) as Range. rewrite wrap_small,Word in Go by lia.
  rewrite Go in At. destruct (Fin.eq_dec j k) as [->|]; [exact Row|discriminate].
Qed.

Variable start : id.
Variable first : function_call.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Let cur j d child := JointInvariant.cur_by (extra:=extra) ptr raw locate units relocate V providers start first Linked Services
  (RemoteConsumer.portable (extra:=extra) raw V providers) (SharedExit.at_label (extra:=extra) raw V providers j d child) j d child.

(** This supplies the fixed handler only. The caller of the miss rule
    must still justify each explanation that enters a variadic adapter. *)
Theorem fixed log rest i p u j q v D c how :
  (forall k, built (files k)) -> (forall k, view_laws files V k) ->
  forallb (fun k => DirectEntry.check V first k (program (files k))) (Ownership.enumerate count) = true ->
  Indirect.child_runtime raw V providers -> LinkedRows.environments L ->
  check ptr i = true -> RemoteVariadic.stable V read i -> PointerBinding.valid c how ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  explains_extended_roots (extra:=extra) files locate units relocate V L start first log rest i i D c how -> entry i D c how ->
  (forall d child bound, BufferedOrigin.fixed_buffer child = true -> entry j d child bound ->
    label_pc (code (files j)) (call_label child) = Some q -> cur j d child bound q (call_machine child)) ->
  forall d child bound receive, let stack := (Suspend i (S p) D c receive,how)::rest in
    GenericMiss.miss_roots files locate relocate V L extra i p u j q D c how d child bound receive ->
    child_account files V L first extra j child bound -> BufferedOrigin.fixed_buffer child = true ->
    PushPlan.body_point raw locate relocate V providers first stack j child bound q v /\
    entry j d child bound /\ JointInvariant.finish (extra:=extra) raw locate V providers first stack j d child bound /\
    cur j d child bound q v.
Proof.
  intros Good Laws Inventory Runtime Envs Rows Stable Valid Cross Parent Entry Select d child bound receive stack Event Account On.
  refine (RemoteFixed.fixed (extra:=extra) raw locate units relocate V providers start first ptr Linked Services Envs
    log i p u j q v rest D c how d child bound receive Cross Parent Entry Event Account On _ (Select _ _ _ On)).
  refine (RemoteFixedRow.activate (extra:=extra) raw locate units relocate V providers read start first i p u j q D c how d child bound receive
    Good Laws Inventory Runtime Stable Entry Valid Event Account On _).
  intros a s cfg F ys words Ask _ _. exact (chosen _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Stable Ask).
Qed.
End Image.
