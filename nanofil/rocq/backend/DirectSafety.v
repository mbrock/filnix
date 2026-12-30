(** When every imported call has a compiled provider, the linker
    bypasses each [[thunk]]. We use the same image theorem with an
    empty library table, so the runtime owes no library contracts. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Memory Semantics ExternalMachine.
From Backend Require Import SelectRuntime SelectTerms SelectCrossEdge FunctionImage ImageViews Amd64Compiled Regs.
From Backend Require SelectReturn Ownership ImageAdmission ImagePolicy DirectCheck DirectManifest
  DirectResources LibraryEmpty LibrarySafety.
Include DirectResources.
Section Checks.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Definition accepts i := match force_pieces (module_code_allocated (program (files i))) with
 | Some os => orb (DirectCheck.check files units V i (fun _ => true) os) (DirectCheck.mixed files units V i os)
 | None => false end.
Definition checked := forallb accepts (Ownership.enumerate count).
End Checks.
Section Direct.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Let files := DirectManifest.image raw V providers.
Let L := DirectManifest.lookup raw V providers.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable start : id.
Variable first : function_call.

Lemma empty_checked : DirectManifest.check raw units V providers = true -> checked files units V = true ->
  LibrarySafety.checked raw units V providers locate relocate LibraryEmpty.empty (fun _ _ => true) = true.
Proof.
  intros Ok Check. apply forallb_forall. intros i I. pose proof (proj1 (forallb_forall _ _) Check i I) as Test.
  unfold accepts in Test. unfold LibrarySafety.accepts,LibrarySafety.accepts_with. fold files.
  destruct (force_pieces _) as [os|]; [|discriminate].
  exact (LibraryEmpty.checks raw units V providers Ok i locate relocate os Test).
Qed.

Lemma empty_grants sites : LibrarySafety.grants raw units V providers locate relocate start first sites
  LibraryEmpty.empty (fun _ _ => true).
Proof.
  intros i D c _ _ _. split; [reflexivity|]. intros x _ _. split; [|discriminate].
  intros _ n sig d args _ Miss. unfold LibraryGeneric.check. rewrite Miss. discriminate.
Qed.

Theorem safe (sites : world -> id -> function_call -> Prop) :
  (forall w i c, sites w i c -> ImagePolicy.selected_sites files locate relocate w i c) ->
  (forall i, built (files i)) -> (forall i, ge_free (env (raw i)) = free_res) ->
  placed files locate units relocate -> image_linked files locate units relocate -> direct_services files locate V ->
  DirectManifest.check raw units V providers = true -> inventory raw V providers first = true ->
  resources_for raw units V providers locate relocate start first sites ->
  ImageAdmission.entry_with files sites (at_file V start) start first -> ready (at_file V start) (program (files start)) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None -> checked files units V = true ->
  safe_execution files locate units relocate V L start first.
Proof.
  intros Use Good Free Place Linked Services Ok Inv Resources Entry Fixed Outside Check.
  exact (LibrarySafety.safe raw units V providers locate relocate start first sites LibraryEmpty.empty (fun _ _ => true)
    Use Good Free Place Linked Services (LibraryEmpty.providers_ok raw units V providers Ok) Inv Resources
    (empty_grants sites) Entry Fixed Outside (empty_checked Ok Check)).
Qed.
End Direct.
