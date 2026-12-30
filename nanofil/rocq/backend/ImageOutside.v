(** A file can call a library and a compiled function through different
    [[thunk|thunks]]. We must choose the proof for each call, even when both
    calls occur in the same function. A call to [free] has its own row
    because it changes the heap without returning a value. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Plan Layout Amd64Memory Amd64Word Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Gimso SelectTerms SelectCrossEdge FunctionImage Amd64File
  Amd64AuditCompiler Amd64Compiled SelectRouting SelectDriver SelectFamilies.
From Backend Require SelectInvoke SelectOutsideForm ImageLibraryLines SelectRun SelectImport SelectTyped LocatedTyped SelectLiveness ImageViews ImagePolicy ImageSelection ImageLibrary ImageRedirect ImageDriver
  ImageEnter ImageLibraryRow ImageFreeRow ImageSafety SelectScope SelectRuntime Regs LinkedIR OpenLocated.

Import ListNotations.
Section File.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Section Listing.
Variable i : id.
Let A := files i.
Let md := program A.
Let E := LinkedIR.E_link L.

Section Caller.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Let w := ImageViews.active_world V i D.
Variable pick : id -> plan_item -> bool.
Variable others : list (plan_item -> bool).
Let redirect := ImageRedirect.redirected files i pick.
Let rest x := fam_outside md x && negb (ImageLibrary.fast_library files locate i relocate w x).

(** Two files can define the same name. A proof about the wrong file
    tells us nothing about the call, so we check the linker's choice.
    Each reachable call that skips both standard proofs needs another
    proof from the caller's list. *)
Definition routes os :=
  (forall j x, In x (items md) -> pick j x = true -> ImageRedirect.resolution files units V i j D x) /\
  forall x l pc, OpenLocated.open_reached E md (env A) c l -> site os md x l pc ->
    rest x = true -> redirect x = false -> existsb (fun g => g x) others = true.

Definition listing_row (test : plan_item -> bool) :=
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a (env A) (table A) ->
    policy_of mode = ImagePolicy.policy files locate units relocate w L i ->
    row (OutsideStep:=E) w md os a (env A) false mode (fun d => d = c) test.

Let other_row (g : plan_item -> bool) := listing_row (fun x => fam_outside md x && g x).

Lemma call_operands : built A -> forall d l, SelectRuntime.ready w md d ->
  SelectLiveness.reached md (env A) d l -> LocatedTyped.located_operands (layout_of md) l.
Proof.
  intros (Valid & [Plain Reads] & _ & [Base _]) f m Ok (fuel & init & first & Neg & Start & Reach).
  exact (SelectTyped.open_operands md (env A) _ _ _ _ _ _ Valid Plain Reads (proj1 Base)
    (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ok))) Start
    (SelectTyped.typed_call w md Valid (env A) f fuel init first Base Ok Neg Start) m Reach).
Qed.

(** A local label does not settle where a call goes. Another file can
    override a weak definition. We check the binding only at the sites
    that use the local proof. *)
Definition local_binding name := exists p, label_pc (code A) name = Some p /\
  (p < List.length (code A))%nat /\ (forall j q, ~ overrides files units i name j q) /\
  forall x, ~ bound_outside files locate units relocate i name x.

Definition direct_binding x := forall line, In line (emitted x) ->
  (exists op suf args, line = Ins op suf args /\ op <> "call"%string) \/
  exists name, line = ins0 "call" [sym name] /\ local_binding name.

Lemma local_calls s choose : built A -> image_linked files locate units relocate ->
  entry files locate relocate w i c -> SelectRuntime.ready w md c ->
  SelectScope.covered_on family md s -> s (call_function c) = true ->
  (forall x, In x (items md) -> choose x = true -> direct_binding x) ->
  listing_row (fun x => fam_fast md x || (fam_call md x && choose x)).
Proof.
  intro FileBuilt. pose proof (call_operands FileBuilt) as Typed.
  destruct FileBuilt as (Valid & _ & (parts & Build & Code & Unique) & Env).
  intros Linked [Honest _] Ready
    (_ & _ & Closed & All) Active Bind os a mode Built Listing Policy x d l pc u -> Path Pass Site Cut Machine Inv.
  change (force_pieces (Regs.module_code_allocated md) = Some parts) in Build.
  rewrite Built in Build. injection Build as <-. rewrite Code in Unique.
  assert (Bound : SelectScope.confined E md (env A) (fun d => d = c) s).
  { apply SelectScope.reached_inside; [exact (proj1 (environment_base _ _ _ Env))|exact Closed|].
    intros d ->. exact (conj (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Active). }
  assert (Calls : SelectScope.outgoing md s (fn x)).
  { apply (SelectScope.outgoing_at _ _ _ Closed (proj1 Site)). destruct Site as [_ [<- _]]. exact (proj1 (Bound c l eq_refl Path)). }
  apply orb_true_iff in Pass as [Fast|Direct].
  { refine (fast_run_by (OutsideStep:=E) w md os a (env A) (fun _ _ _ => false) false false Built Unique Typed Valid s All mode _ Env Honest x c l pc u Calls Fast Site Cut Machine Inv).
    intros v dst At. unfold stays. rewrite Policy. unfold ImagePolicy.policy. cbn [SelectRun.leaves].
    unfold ImagePolicy.leaves,foreign,destination. fold A. rewrite Listing.
    assert (Decode : file_decode (output_lines os) SelectImport.fast_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
    cbn [code]. rewrite Decode.
    unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range.
    assert (Found : line_at (addr A) (SelectRuntime.word_at v (get_reg S64 RSI v)) = Some dst) by (rewrite Listing; exact At).
    unfold FunctionImage.lookup. fold A. rewrite Found.
    destruct (accessible S64 _ _); [destruct (Fin.eq_dec i i); [reflexivity|contradiction]|reflexivity]. }
  apply andb_true_iff in Direct as [Call Pick]. rewrite <- fam_call_false in Call.
  refine (call_run_by (OutsideStep:=E) w md os a (env A) (fun _ _ _ => false) false false Built Unique Typed Valid s All mode Honest x c l pc u Calls Call Site Cut Machine Inv _).
  intros line Member v. destruct (Bind x (proj1 Site) Pick line Member) as [(op & suf & args & -> & Other)|
      (name & -> & p & Label & Size & Local & Inside)].
    + now apply ordinary_here.
    + unfold stays. rewrite Policy. exact (ImageLibrary.direct_here files locate i units relocate name p v Linked Local Inside Label Size).
Qed.

(** The runtime describes the two words before a function object.
    The loader also supplies its base, its zero signature, the address
    of the adapter and the private body address that the adapter reads.
    We need those facts only where the linker keeps both calls local. *)
Definition named_binding x := forall ord eb off op idx d name sig args g,
  action x = Instruction ord eb off op ->
  SelectInvoke.decode_named (unmark op) = Some (idx,d,TEntry name (SigNumber sig),args) ->
  SelectImport.variadic_site md name g ->
  local_binding (SelectOutsideForm.target name sig) /\ local_binding (getter_symbol (name_text name)) /\
  SelectImport.variadic_link w md (addr A) name g.

Lemma named_calls s choose : built A -> image_linked files locate units relocate ->
  entry files locate relocate w i c -> SelectRuntime.ready w md c ->
  SelectScope.covered_on family md s -> s (call_function c) = true ->
  (forall x, In x (items md) -> choose x = true -> named_binding x) ->
  listing_row (fun x => fam_variadic md x && choose x).
Proof.
  intro FileBuilt. pose proof (call_operands FileBuilt) as Typed.
  destruct FileBuilt as (Valid & _ & (parts & Build & Code & Unique) & Env).
  intros Linked [Honest _] Ready
    (_ & _ & Closed & All) Active Bind os a mode Built Listing Policy x d l pc u -> Path Pass Site Cut Machine Inv.
  change (force_pieces (Regs.module_code_allocated md) = Some parts) in Build.
  rewrite Built in Build. injection Build as <-. rewrite Code in Unique.
  assert (Bound : SelectScope.confined E md (env A) (fun d => d = c) s).
  { apply SelectScope.reached_inside; [exact (proj1 (environment_base _ _ _ Env))|exact Closed|].
    intros d ->. exact (conj (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Active). }
  assert (Scope : s (fn x) = true).
  { destruct Site as [_ [<- _]]. exact (proj1 (Bound c l eq_refl Path)). }
  apply andb_true_iff in Pass as [Pass Pick].
  refine (thunk_run_by (OutsideStep:=E) w md os a (env A) (fun _ _ _ => false) false false Built Unique Typed Valid s All mode
    (table A) false false true ltac:(discriminate) Honest x c l pc u Scope
    (SelectScope.outgoing_at _ _ _ Closed (proj1 Site) Scope) ltac:(discriminate) _ ltac:(discriminate) Pass Site Cut Machine Inv).
  intros _ ord eb off op idx dest name sig args g Act Decode Direct.
  destruct (Bind x (proj1 Site) Pick _ _ _ _ _ _ _ _ _ _ Act Decode Direct) as
    ((p & Label & Size & Local & Inside) & (q & Get & Last & Here & Getter) & Link).
  split; [rewrite Listing in Link; exact Link|]. split.
  - apply ImageLibraryLines.caller. intro v. unfold stays. rewrite Policy.
    exact (ImageLibrary.direct_here files locate i units relocate _ p v Linked Local Inside Label Size).
  - split.
    + intro v. unfold stays. rewrite Policy.
      change (ImagePolicy.leaves files locate relocate i (ins0 "call" [plt (getter_symbol (name_text name))]) v = false).
      pose proof (ImageLibrary.direct_here files locate i units relocate _ q v Linked Here Getter Get Last) as At.
      unfold ImagePolicy.leaves,foreign,destination,file_decode,local_call,outside_call in At |- *. cbn [helper_form ins0 plt sym] in At |- *.
      unfold A in Get. now rewrite Get in At |- *.
    + split; intros v dst At; unfold stays; rewrite Policy; unfold ImagePolicy.policy; cbn [SelectRun.leaves];
        unfold ImagePolicy.leaves,foreign,destination; fold A; rewrite Listing; cbn [code].
      * assert (D0 : file_decode (output_lines os) SelectAdapterCall.generic_line = Some (Extra (Indirect (mkAddress RSI 8)))) by reflexivity.
        rewrite D0. assert (Found : line_at (addr A) (SelectRuntime.word_at v (effective_address (mkAddress RSI 8) v)) = Some dst) by (rewrite Listing; exact At). unfold FunctionImage.lookup. fold A. rewrite Found.
        destruct (accessible S64 _ _); [destruct (Fin.eq_dec i i); [reflexivity|contradiction]|reflexivity].
      * assert (D0 : file_decode (output_lines os) SelectFastCall.indirect_line = Some (Extra (Indirect (mkAddress RSI 0)))) by reflexivity.
        rewrite D0. unfold effective_address. cbn [address_base address_displacement]. rewrite Z.add_0_r,wrap_small by apply get_reg_range.
        assert (Found : line_at (addr A) (SelectRuntime.word_at v (get_reg S64 RSI v)) = Some dst) by (rewrite Listing; exact At). unfold FunctionImage.lookup. fold A. rewrite Found.
        destruct (accessible S64 _ _); [destruct (Fin.eq_dec i i); [reflexivity|contradiction]|reflexivity].
Qed.

(** The caller may have several proofs for a single instruction. Each
    proof must follow the same routing policy, so we can use any one
    whose guard accepts the instruction. *)
Lemma remainder :
  built A -> image_linked files locate units relocate -> links_at files locate units relocate V L i ->
  entry files locate relocate w i c -> SelectRuntime.ready w md c ->
  Forall other_row others ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a (env A) (table A) ->
    policy_of mode = ImagePolicy.policy files locate units relocate w L i ->
    routes os -> row (OutsideStep:=E) w md os a (env A) false mode (fun d => d = c) rest.
Proof.
  intros Good Linked Links Entry Ready Rows os a mode Built Listing Policy [Resolve Cover]
    x d l pc u -> Path Test Site.
  pose proof Test as Outside. unfold rest in Outside. apply andb_true_iff in Outside as [Outside _].
  destruct (redirect x) eqn:Chosen.
  - refine (ImageRedirect.redirected_row files locate units relocate V L i D c Good Linked Links Entry Ready
      os a mode Built Listing Policy pick Resolve x c l pc u eq_refl Path _ Site).
    exact (proj2 (andb_true_iff _ _) (conj Outside Chosen)).
  - destruct (proj1 (existsb_exists _ _) (Cover x l pc Path Site Test Chosen)) as (g & Member & Pass).
    rewrite Forall_forall in Rows.
    exact (Rows g Member os a mode Built Listing Policy x c l pc u eq_refl Path
      (proj2 (andb_true_iff _ _) (conj Outside Pass)) Site).
Qed.

(** The saved address can point into the same file even when the
    image contains other files. In that case the caller resumes under
    the same routing policy that brought control to the return. *)
Lemma return_channel s : built A -> entry files locate relocate w i c ->
  ImageDriver.returns_only md s = true ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a (env A) (table A) ->
    policy_of mode = ImagePolicy.policy files locate units relocate w L i ->
    channel_on (OutsideStep:=E) w md os a (env A) false mode (fun d => d = c) s.
Proof.
  intros (Valid & [Plain Reads] & (parts & Build & Code & Unique) & Env) [Honest _] Checks os a mode Built _ _.
  change (force_pieces (Regs.module_code_allocated md) = Some parts) in Build.
  rewrite Built in Build. injection Build as <-.
  refine (ImageDriver.return_channel E w md (env A) os a mode c s Valid Plain Reads Built _ Env Honest Checks).
  now rewrite Code in Unique.
Qed.

(** After the call returns, the caller still has to read its result
    and continue with the next instruction. The proof for the file
    supplies these steps. It can use our proofs for calls to [free]
    and to functions outside the file. *)
Definition fixed_inputs s :=
  s (call_function c) = true /\ SelectScope.covered_on family md s /\
  Forall other_row others /\
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os ->
    A = File md (output_lines os) (rt A) a (env A) (table A) ->
    policy_of mode = ImagePolicy.policy files locate units relocate w L i ->
    let task := row (OutsideStep:=E) w md os a (env A) false mode (fun d => d = c) in
    routes os /\ channel_on (OutsideStep:=E) w md os a (env A) false mode (fun d => d = c) s /\
    (task (fam_outside md) -> task (fam_free md) -> Forall task (present_for md false false s)).
End Caller.

(** The proof for a fixed entry uses its own calling convention. A
    caller that receives a buffer still needs a separate proof. *)
Lemma file_rows :
  forall (Linked : image_linked files locate units relocate) (Services : services_at files locate V i),
  built A -> free_at files locate units relocate i -> links_at files locate units relocate V L i ->
  forall D c, let w := ImageViews.active_world V i D in
    entry files locate relocate w i c -> SelectRuntime.ready w md c ->
    (exists pick others s, fixed_inputs D c pick others s) ->
    ImageSelection.supplied E w md (env A) (rt A) c (addr A)
      (ImageSelection.mode files locate units relocate V L i D Linked Services).
Proof.
  intros Linked Services Good Free Links D c w Entry Ready (pick & others & s & Active & Covered & Extra & Rows).
  apply (ImageLibraryRow.supply_scope files locate units relocate V L i D c Good Linked Links Entry Services s Active Covered).
  intros os a mode Built Listing Policy.
  destruct (Rows os a mode Built Listing Policy) as (Routes & Channels & Ordinary).
  split; [exact Channels|]. split.
  - exact (remainder D c pick others Good Linked Links Entry Ready Extra os a mode Built Listing Policy Routes).
  - intro Outside. apply (Ordinary Outside).
    apply (ImageFreeRow.free_row files locate units relocate V L i D c Good Linked Free Links Entry os a mode Built Listing).
    now rewrite Policy.
Qed.
End Listing.

Variable start : id.
Variable first : function_call.
Variable scope : id -> bool.

(** Different callers can reach different parts of the same file.
    For each entry with a fixed argument list, we still have to prove
    that its instructions run safely and return the expected results. *)
Definition scope_inputs := forall i D c, scope i = true ->
  let w := ImageViews.active_world V i D in
  entry files locate relocate w i c -> ImageEnter.called files locate units relocate V L start first i D c ->
  SelectRuntime.ready w (program (files i)) c -> exists pick others s, fixed_inputs i D c pick others s.

Theorem assemble : scope_inputs ->
  forall (Linked : image_linked files locate units relocate) (Services : direct_services_on files locate V scope),
  (forall i, scope i = true -> built (files i)) -> external_free_on files locate units relocate scope ->
  image_links_on files locate units relocate V L scope ->
  forall i D c (InScope : scope i = true), let A := files i in let w := ImageViews.active_world V i D in
    entry files locate relocate w i c -> ImageEnter.called files locate units relocate V L start first i D c ->
    SelectRuntime.ready w (program A) c ->
    ImageSelection.supplied (LinkedIR.E_link L) w (program A) (env A) (rt A) c (addr A)
      (ImageSelection.mode files locate units relocate V L i D Linked (Services i InScope)).
Proof.
  intros Inputs Linked Services Good Free Links i D c InScope A w Entry Called Ready.
  exact (file_rows i Linked (Services i InScope) (Good i InScope) (Free i InScope) (Links i InScope)
    D c Entry Ready (Inputs i D c InScope Entry Called Ready)).
Qed.

(** The image proof can use the instruction proofs directly. It does
    not need a separate invariant for each fixed entry. *)
Theorem fixed_rows : scope_inputs -> ImageSafety.fixed_rows_on files locate units relocate V L start first scope.
Proof.
  intros Inputs _ Linked Services Good _ _ _ Free _ Links i D c InScope A w Entry Called Ready.
  left. exact (assemble Inputs Linked Services Good Free Links i D c InScope Entry Called Ready).
Qed.
End File.
