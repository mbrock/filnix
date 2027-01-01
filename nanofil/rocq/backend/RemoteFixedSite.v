(** We check the providers once for each selected dispatch.
    The linked call identifies a provider by name. The adapter word
    then ties that provider to the file the machine entered. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require PointerRuntime.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Compiled Gimso SelectTerms SelectRuntime
  SelectCrossEdge FunctionImage ImageViews ImageExtended SelectDriver SelectIndirectLink.
From Backend Require DirectManifest NextChoice Joint JointFamilies JointInvariant PointerPlan RawPlan
  SelectDynamicForm RemoteFixedRow RemoteVariadic RemoteFixed RemoteConsumer GenericMiss UniqueCheck
  LibraryOffer DirectEntry Ownership Indirect LinkedRows PointerBinding BufferedOrigin Push PushPlan SharedExit
  RemoteRows RemoteJoint SelectImportLane SelectImport Eligible PacketRoot DirectGrants FixedActivation
  RemoteSelect BufferedRestart SendCut IndirectStartup.
Import ListNotations.
Local Open Scope Z_scope.

(** Startup can expose a word only if the processor can read it and
    the runtime promises to preserve its address and contents. *)
Definition startup (slots : list Z) (v : machine) a :=
  if existsb (Z.eqb a) slots && accessible S64 a v then Some (word_at v a) else None.

Lemma stable {count} (V : @views count) slots v :
  (forall a, In a slots -> forall t m, represents_memory (shared_world V) t m ->
    accessible S64 a t = true /\ word_at t a = word_at v a) ->
  forall i, RemoteVariadic.stable V (startup slots v) i.
Proof.
  intros Keep i a x. unfold startup. destruct (_ && _) eqn:Ok; [|discriminate].
  injection 1 as <-. apply andb_true_iff in Ok as [Here _].
  apply existsb_exists in Here as (b & Member & Same). apply Z.eqb_eq in Same. subst b.
  exact (Keep a Member).
Qed.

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
    Both adapters use the same routing check. A variadic adapter also
    reads the address of its private body. *)
Definition provider both i result args (pair : name * id) := let '(n,k) := pair in
  match function_lower (at_file V i) n, find_fn (env (files i)) n, find_fn (env (files k)) n with
  | Some b, None, Some (Semantics.Defined f) => if variadic_func f && negb both then true else
      (if variadic_func f then
        RemoteVariadic.check raw owner V locate read i k n f (mkCallSite n result n args [] JRetVoid) &&
        RemoteRows.simple (program (files k)) f
       else RemoteFixedRow.row raw V providers read i k args f) &&
      match read (b+8) with
      | Some x => match locate x with Some (j,_) => if Fin.eq_dec j k then true else false | None => false end
      | None => false end
  | _,_,_ => true end.

Definition site both i x := match action x with
  | Instruction _ _ _ op => match SelectDynamicForm.decode op with
    | Some (_,dest,_,_,args,_,_,_,_) =>
        forallb (provider both i (SelectImportLane.binding_of (context x) dest) args) providers
    | None => false end
  | _ => false end.
Definition scan both (ptr : JointInvariant.test count) i := let md := program (files i) in
  match force_pieces (module_code_allocated md) with
  | Some os => forallb (fun x => negb (ptr i os x) || site both i x) (items md)
  | None => false end.
Definition check := scan false.
Definition combined := scan true.

(** The ordinary startup inventory covers the headers. A provider can
    lack a local caller even when another file calls its adapter. The
    combined check reads the body word before it knows whether the
    packet is short, so the argument count cannot filter these calls. *)
Section Loader.
Variable T : ImageEnvironment.table.
Variable request ptr : JointInvariant.test count.
Let existing := IndirectStartup.slots raw V providers T request.

Definition missing :=
  let calls := IndirectStartup.selected raw V providers
    (fun i os x => ptr i os x && IndirectStartup.calls i os x) in
  nodup Z.eq_dec (flat_map (fun pair : name * id => let '(n,k) := pair in
    match function_lower (shared_world V) n, find_fn (env (files k)) n with
    | Some _, Some (Semantics.Defined f) =>
      if variadic_func f && existsb (fun site =>
        match find_fn (env (files (fst site))) n with None => true | Some _ => false end) calls then
        match linked_word (rt (files k)) (impl_symbol 0 (name_text n) ++ ".body")%string 0 with
        | Some a => if existsb (Z.eqb a) existing then [] else [a]
        | None => [] end
      else []
    | _,_ => [] end) providers).

Definition preserved v := forall a, In a missing -> forall t m, represents_memory (shared_world V) t m ->
  accessible S64 a t = true /\ word_at t a = word_at v a.

Definition loaded v := startup (existing ++ missing)%list v.
End Loader.

Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable arms : JointFamilies.tests count.
Let ptr := JointFamilies.ptr arms.
Let local := JointFamilies.local arms.
Hypothesis Local : PointerPlan.named_only local.
Variable start : id.
Variable first : function_call.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Section Rows.
Hypothesis Pass : Joint.checked_with raw units V providers locate relocate library provide marks (JointFamilies.dyn arms) local = true.

(** Lowering may fuse the raw call with its pointer check. Decoding
    the selected instruction recovers the same arguments in either case. *)
Lemma decoded both i g b r tmp args : scan both ptr i = true ->
  In (IFunc g) (program (files i)) -> In b (fn_blocks g) -> In (RawCall r (Tmp tmp) args) (b_insts b) ->
  exists result, forallb (provider both i result args) providers = true.
Proof.
  intros Rows Member Block Raw.
  destruct (PointerPlan.checked raw units V providers locate relocate library provide marks ptr local Local Pass
    _ _ _ _ _ _ Member Block Raw) as (os & x & ord & eb & off & idx & p & sig & rt & ch & size & cells & need & out & On & Build & Here & _ & Act).
  unfold scan in Rows. cbv zeta in Rows. fold owner files in Build,Here. rewrite Build in Rows.
  apply forallb_forall with (x:=x) in Rows; [|exact Here]. rewrite On in Rows. cbn [negb orb] in Rows.
  unfold site in Rows. rewrite Act in Rows.
  match type of Rows with context [SelectDynamicForm.decode ?op] =>
    destruct (SelectDynamicForm.decode op) as [[[[[[[[[a dest] v] tag] actual] sz] cs] nd] res]|] eqn:Dec end; [|discriminate].
  apply SelectDynamicForm.decode_spec in Dec as [Eq _]. unfold RawPlan.dispatch,SelectDynamicForm.dispatch in Eq.
  injection Eq. intros; subst.
  match goal with E : Abi.fast_args _ = Abi.fast_args _ |- _ => apply PointerPlan.injective in E; subst end.
  eexists. exact Rows.
Qed.

(** Two files could have equal environments. The loader and the
    machine must agree on the file that owns the address, too. *)
Lemma chosen both i p u j q D c how d a s cfg F :
  scan both ptr i = true -> RemoteVariadic.stable V read i ->
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a s cfg F ->
  let f := call_function a in let md := program (files j) in
  RemoteFixedRow.row raw V providers read i j (site_args s) f = true /\
  (both = true -> variadic_func f = true -> Eligible.eligible md f = true /\ setjmp_func f = false /\
    SelectImport.variadic_link (active_world V j d) md (addr (files j)) (fn_name f) f /\ RemoteRows.simple md f = true).
Proof.
  intros Check Stable (_ & _ & Route & _ & _ & xs & f & label & sig & thread & _ & _ & _ &
    (g & b & tmp & Member & Block & Raw) & _ & Lower & Rep & _ & _ & Bound & _ & _ & Link & _ & Name & _ & _ & _ & -> & _).
  cbv zeta. cbn [call_function].
  destruct (variadic_func f && negb both) eqn:Skip.
  { apply andb_true_iff in Skip as [Var Off]. split; [unfold RemoteFixedRow.row; now rewrite Var|].
    intros ->. discriminate. }
  destruct (decoded _ _ _ _ _ _ _ Check Member Block Raw) as [result Rows].
  set (n := site_name s) in *. unfold L,NextChoice.links in Link.
  destruct (find_fn (env (files i)) n) eqn:Absent; [discriminate|].
  destruct (owner n) as [k|] eqn:Own; [|discriminate].
  destruct (find_fn (env (files k)) n) as [[h|]|] eqn:Find; try discriminate. injection Link as _ Eq. subst h.
  assert (MemberRow : In (n,k) providers).
  { unfold owner,DirectManifest.owner in Own. destruct (find _ _) as [[m z]|] eqn:H; [|discriminate].
    apply find_some in H as [InRow Same]. cbn in Same,Own. apply term_eqb_eq in Same. injection Own as <-. now subst. }
  apply forallb_forall with (x:=(n,k)) in Rows; [|exact MemberRow].
  change (function_lower (at_file V i) n = Some (get_reg S64 RSI u)) in Lower.
  unfold provider in Rows. rewrite Absent,Find,Lower,Skip in Rows. apply andb_true_iff in Rows as [Row At].
  destruct (read _) as [x|] eqn:Read; [|discriminate].
  destruct (Stable _ _ Read u _ Rep) as [_ Word].
  destruct (UniqueCheck.named_or_indirect files locate relocate i _ _ _ _ Route) as [(ad & Dec & Go)|(nm & z & Bad & _)]; [|discriminate].
  assert (Decode : file_decode (code (files i)) generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
  rewrite Decode in Dec. injection Dec as <-.
  change (locate (word_at u (wrap S64 (get_reg S64 RSI u + 8))) = Some (j,q)) in Go.
  pose proof (get_reg_range S64 RSI u) as Range. rewrite wrap_small,Word in Go by lia.
  rewrite Go in At. destruct (Fin.eq_dec j k) as [->|]; [|discriminate].
  destruct (variadic_func f) eqn:Var; [|split; [exact Row|intros _ Bad;discriminate]].
  split; [unfold RemoteFixedRow.row; now rewrite Var|]. intros _ _.
  apply andb_true_iff in Row as [Test Simple].
  destruct (RemoteVariadic.inspected raw owner V locate read i k n f _ d Stable Test) as (Tested & Plain & _ & LinkedBody & _).
  rewrite Name. exact (conj Tested (conj Plain (conj LinkedBody Simple))).
Qed.

Let cur j d child := JointInvariant.cur_by (extra:=extra) ptr raw locate units relocate V providers start first Linked Services
  (RemoteConsumer.portable (extra:=extra) raw V providers) (SharedExit.at_label (extra:=extra) raw V providers j d child) j d child.

(** This supplies the fixed handler only. The caller of the miss rule
    must still justify each explanation that enters a variadic adapter. *)
Theorem fixed {both} log rest i p u j q v D c how :
  (forall k, built (files k)) -> (forall k, view_laws files V k) ->
  forallb (fun k => DirectEntry.check V first k (program (files k))) (Ownership.enumerate count) = true ->
  PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first -> LinkedRows.environments L ->
  scan both ptr i = true -> RemoteVariadic.stable V read i -> PointerBinding.valid c how ->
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
  intros a s cfg F ys words Ask _ _. exact (proj1 (chosen both _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Stable Ask)).
Qed.

End Rows.

(** The named selector starts the fixed child. Its dynamic calls still
    need a separate rule. The variadic child uses the checked private
    body and the receipt for this call. *)
Theorem missed log rest i p u j q v D c how :
  SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first ->
  BufferedRestart.dynamic (extra:=extra) (arms:=arms) raw locate units relocate V providers start first Linked Services
    (RemoteConsumer.portable (extra:=extra) raw V providers) ->
  PointerRuntime.reached (extra:=extra) raw locate units relocate V providers start first -> FixedActivation.admission (at_file V start) (files start) first ->
  DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_roots (extra:=extra) raw units V providers locate relocate library provide marks start first ->
  combined ptr i = true -> RemoteVariadic.stable V read i -> PointerBinding.valid c how ->
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v ->
  explains_extended_roots (extra:=extra) files locate units relocate V L start first log rest i i D c how -> entry i D c how ->
  Push.missed (extra:=extra) files locate relocate V L first
    (RemoteJoint.inv (extra:=extra) ptr raw locate units relocate V providers start first Linked Services
      (SharedExit.at_label (extra:=extra) raw V providers)) i p u j q v rest D c how.
Proof.
  intros Checks Dynamic Runtime Initial Grants Supply Rows Stable Valid Cross Parent Entry.
  pose proof Checks as (Good & _ & Envs & _ & Laws & _ & Inventory & (Pass & _) & _).
  refine (RemoteConsumer.missed (extra:=extra) raw locate units relocate V providers start first Linked Services arms
    library provide marks (JointFamilies.dyn arms) local log rest i p u j q v D c how Good Laws Inventory Runtime Initial Envs Pass
    Grants Supply Cross Parent Entry (fixed Pass (both:=true) log rest i p u j q v D c how Good Laws Inventory Runtime Envs
      Rows Stable Valid Cross Parent Entry (fun d child bound => RemoteSelect.select (extra:=extra) (arms:=arms)
        raw locate units relocate V providers library provide marks start first Linked Services Checks Grants Supply Dynamic j d child bound q)) _).
  intros d child bound receive md f (a & s & cfg & F & ys & words & fr & Ask & _ & Eq & _) _ Adapter.
  unfold f. rewrite Eq in Adapter |- *. cbn [BufferedOrigin.with_arguments call_function].
  apply (proj2 (chosen Pass true _ _ _ _ _ _ _ _ _ _ _ _ _ Rows Stable Ask) eq_refl).
  exact (proj1 (proj1 (andb_true_iff _ _) Adapter)).
Qed.
End Image.

(** The combined scan checks the value at each added address against
    the private label. A missing label or an unreadable slot fails
    that same check. *)
Section Startup.
Context {count : nat} (raw : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (V : @views count) (providers : list (name * Fin.t count)) (T : ImageEnvironment.table)
  (request ptr : JointInvariant.test count) (v : machine).
Let words := loaded raw V providers T request ptr v.
Definition loader := forallb (combined raw locate V providers words ptr) (Ownership.enumerate count).

(** Both scans use the same words. Their stability depends only on the
    two inventories and does not require either body check to pass. *)
Lemma stable_loaded : IndirectStartup.preserved raw V providers T request v ->
  preserved raw V providers T request ptr v -> forall i, RemoteVariadic.stable V words i.
Proof.
  intros Old New i. apply stable. intros a Member. apply in_app_iff in Member as [Here|Here].
  - exact (Old a Here).
  - exact (New a Here).
Qed.

Theorem ready : loader = true -> IndirectStartup.preserved raw V providers T request v ->
  preserved raw V providers T request ptr v -> forall i,
  combined raw locate V providers words ptr i = true /\ RemoteVariadic.stable V words i.
Proof.
  intros Check Old New i. split.
  - exact (proj1 (forallb_forall _ _) Check i (Ownership.full _ i)).
  - exact (stable_loaded Old New i).
Qed.
End Startup.
