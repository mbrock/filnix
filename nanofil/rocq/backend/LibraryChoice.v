(** The same call instruction can enter a local [[thunk]] or jump to
    another file. The manifest tells us which path to prove. Only a
    registered call through the local thunk can use a library grant. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Memory Semantics ExternalMachine.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage ImageRedirect Amd64Compiled
  Amd64ProcedureLoop Amd64File Gimso SelectRep SelectDriver SelectInvoke SelectFamilies.
From Backend Require ImageViews SelectRuntime SelectScope ImagePolicy LinkedRows PacketRoot
  DirectFrame DirectMachine DirectSelect DirectManifest ImageLocalBindings Regs.
From Backend Require LibraryMixed LibraryOffer LibrarySegment LibraryGeneric LibraryFree DirectCheck.
Import ListNotations.
Local Open Scope Z_scope.
Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Let files := DirectManifest.image raw V providers.
Let L := DirectManifest.lookup raw V providers.
Variable i : id.
Variable D : SelectRuntime.footprint.
Variable c : function_call.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let md := program A.
Let ge := env A.
Definition check x := match request x with
  | Some (n,sig,d,args) => match DirectManifest.owner providers n with
    | Some _ => DirectManifest.row raw units V providers i n d args && DirectCheck.route files units V i x
    | None => LibraryMixed.runtime raw V providers locate relocate library i n sig d args ||
        LibraryGeneric.check raw locate relocate V providers library i n sig d args end
  | None => false end.
Definition named n : LibraryOffer.manifest := fun k => if term_eqb k n then library i n else None.
Definition grant x := forall n sig d args, request x = Some (n,sig,d,args) ->
  DirectManifest.owner providers n = None ->
  if LibraryMixed.runtime raw V providers locate relocate library i n sig d args
  then LibraryOffer.contract w (addr A) ge (named n) md c
  else LibraryGeneric.check raw locate relocate V providers library i n sig d args = true ->
       LibraryGeneric.grant raw V providers library i D c n.
(** Free has its own runtime contract. We ask for it only when a
    selected function uses the registered implementation. *)
Definition enabled := match library i free_name, DirectManifest.owner providers free_name with
  | Some r,None => LibraryFree.check files locate relocate i (ImageViews.shared_world V) r
  | _,_ => false end.
Definition grants (s : func -> bool) := forall x, In x (items md) -> s (fn x) = true ->
  (fam_outside md x = true -> grant x) /\
  (enabled = true -> fam_free md x = true -> SelectFree.free_links w (addr A) md ge).

(** A compiled provider takes precedence even if the runtime also
    lists the name. We ask for the helper's contract only when the
    caller has no compiled provider and the address checks succeed. *)
Lemma choose x : DirectManifest.providers_ok raw units V providers = true ->
  check x = true -> grant x -> DirectSelect.path files locate units relocate V L i D c x.
Proof.
  intros Ok Test Grant. unfold check in Test.
  destruct (request x) as [[[[n sig] d] args]|] eqn:Request; [|discriminate].
  exists n,sig,d,args. split; [exact Request|].
  destruct (DirectManifest.owner providers n) eqn:Owner.
  - left. apply andb_true_iff in Test as [_ Route].
    destruct (DirectCheck.sound files units V i D x Route) as (j & k & tag & dest & params & dst & q & Req & Fast & Over).
    rewrite Request in Req. injection Req as <- <- <- <-.
    exists j,dst,q. split; [exact Fast|]. split; [exact Over|].
    apply (DirectManifest.owned_rows raw units V providers Ok i D n). congruence.
  - right. specialize (Grant n sig d args Request Owner).
    destruct (LibraryMixed.runtime _ _ _ _ _ _ _ _ _ _ _) eqn:Fast.
    2: { cbn [orb] in Test.
      destruct (LibraryGeneric.checked raw locate relocate V providers library i units D c n sig d args Test (Grant Test))
        as (lib & b & obj & dst & g & Law & Miss & Row & Find & Ext & Free & Ret & Object & Pin & Header & Entry & Cap & Gone & Symbol & Outside & NoOverride & NoBound).
      exists dst,g. do 6 (split; [assumption|]). right. exists lib,b,obj. repeat (first [assumption | split]). }
    destruct (LibraryMixed.checked_runtime raw units V providers locate relocate library i n sig d args Owner Fast) as [r Bound].
    pose proof Bound as (_ & _ & Miss & _ & _ & _ & _ & _ & _ & _ & _ & _ & Gone & Symbol & Outside & _ & _ & _ & NoOverride & NoBound & _).
    exists (LibraryMixed.destination r),(LibraryMixed.getter r). do 6 (split; [assumption|]).
    left. exists (named n). split; [exact Grant|].
    intros label rest jump. set (site := mkCallSite label d n args rest jump).
    destruct (LibrarySegment.checked raw units V providers locate relocate library i D site sig r Bound) as (_ & _ & Row).
    unfold LibrarySegment.row,named. cbn [site_name]. rewrite term_eqb_refl. exact Row.
Qed.

Definition checks_with provide s os :=
  let t := fun f => s f && no_local_objects f in
  ((DirectFrame.flat md s && SelectScope.all_on (family_with true false) md s &&
    SelectScope.all_on (DirectSelect.selected_by enabled provide os) md s) ||
   (forallb (SelectScope.includes (fun f => negb (s f) || no_local_objects f)) md &&
    SelectScope.closed_calls md t && ImageLocalBindings.checked md (code A) t &&
    SelectScope.all_on (family_with true false) md t && SelectScope.all_on (DirectSelect.mixed_by enabled provide os) md t)) &&
  SelectScope.all_on (fun prog x => negb (fam_outside prog x) || check x) md s.
Definition checks := checks_with (DirectGetter.library files V i).
Theorem start provide s os p : DirectGetter.supply files locate relocate V i D c provide ->
  (forall j, built (files j)) -> image_linked files locate units relocate ->
  DirectManifest.providers_ok raw units V providers = true -> ge_free ge = free_res -> PacketRoot.stack_space w c -> grants s ->
  services_at files locate V i -> LinkedRows.environments L ->
  force_pieces (Regs.module_code_allocated md) = Some os -> checks_with provide s os = true -> s (call_function c) = true ->
  SelectRuntime.honest w (rt A) -> returns_outside (addr A) c -> ImagePolicy.selected_sites files locate relocate w i c ->
  SelectRuntime.ready w md c -> label_pc (code A) (call_label c) = Some p ->
  DirectMachine.cursor files locate units relocate V L i D c p (call_machine c).
Proof.
  intros Supply All Linker Ok Free Space Grants Services Envs Built Checks Admit Honest Outside Sites Ready At.
  unfold checks_with in Checks. apply andb_true_iff in Checks as [Cases Resolve].
  assert (Scope : exists sc, (SelectScope.all_on (family_with true false) md sc = true /\ DirectSelect.cases_by files i enabled provide sc os) /\ sc (call_function c) = true /\
    (forall f, sc f = true -> s f = true)).
  { apply orb_true_iff in Cases as [Flat|Nested].
    - rewrite !andb_true_iff in Flat. destruct Flat as [[F Fam] Sel].
      exists s. split; [split; [exact Fam|left; now split]|auto].
    - rewrite !andb_true_iff in Nested. destruct Nested as [[[[Names Closed] Bind] Fam] Sel].
      exists (fun f => s f && no_local_objects f). split.
      + split; [exact Fam|right]. split; [exact Closed|]. split; [|now split].
        intros f H. apply andb_true_iff in H as [_ H]. unfold no_local_objects in H. destruct (local_objects f); congruence.
      + split; [|intros f H; now apply andb_true_iff in H as [H _]].
        pose proof (proj1 (forallb_forall _ _) Names _ (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready)))) as N.
        change (negb (s (call_function c)) || no_local_objects (call_function c) = true) in N.
        now rewrite Admit in N |- *. }
  destruct Scope as (sc & [Family Good] & Entry & Sub).
  refine (DirectSelect.start_by files locate units relocate V L i D c enabled provide sc os p Supply All Linker Space
    (DirectManifest.owned_route raw units V providers locate relocate Linker Ok i D c)
    Services Envs Built Family Good _ _ Entry Honest Outside Sites Ready At).
  { intros x X Here On Call. split; [|exact (conj Free (proj2 (Grants x X (Sub _ Here)) On Call))].
    unfold enabled in On. destruct (library i free_name) as [r|]; [|discriminate].
    destruct (DirectManifest.owner providers free_name); [discriminate|].
    exact (LibraryFree.routing files locate relocate i w units r On). }
  intros x X Here Call.
  apply Sub in Here. pose proof (SelectScope.checked_on _ _ _ _ Resolve X Here) as Route.
  cbn beta in Route. change (fam_outside md x = true) in Call. rewrite Call in Route.
  exact (choose x Ok Route (proj1 (Grants x X Here) Call)).
Qed.
End Image.
