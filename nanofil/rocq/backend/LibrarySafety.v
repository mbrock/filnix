(** Each file has its own names for the data that a call may read.
    We check the names and frame records once at the root. At each
    reachable entry we use those checks to start the instruction proof. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64File Gimso SelectRep SelectRuntime SelectTerms
  SelectCrossEdge SelectImport FunctionImage ImageViews Amd64Compiled Regs Amd64ProcedureLoop.
From Backend Require LinkedIR LinkedRows SelectReturn PacketRoot ImageEnter Ownership ImageAdmission ImagePolicy.
From Backend Require DirectSafety DirectManifest DirectMachine.
From Backend Require LibraryChoice LibraryOffer DirectManifest DirectPrefix.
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
Let called := ImageEnter.called files locate units relocate V L start first.
Let W := active_world V.
Variable sites : world -> id -> function_call -> Prop.
Let admitted := ImageAdmission.entry_with files sites.
Definition cursors := forall i D c p, admitted (W i D) i c -> called i D c ->
  ready (W i D) (program (files i)) c -> PacketRoot.stack_space (W i D) c ->
  PacketRoot.overflow_backed (W i D) c -> label_pc (code (files i)) (call_label c) = Some p ->
  DirectMachine.cursor files locate units relocate V L i D c p (call_machine c).

(** The prefix proof only asks where a compiled call goes after the
    machine actually crosses into another file. A library call runs
    inside the current cursor and never pushes an image frame. *)
Theorem safe_by : (forall i, built (files i)) -> (forall i, ge_free (env (raw i)) = free_res) ->
  placed files locate units relocate -> image_linked files locate units relocate ->
  DirectManifest.providers_ok raw units V providers = true -> DirectSafety.inventory raw V providers first = true ->
  DirectSafety.resources_for raw units V providers locate relocate start first sites ->
  admitted (at_file V start) start first -> ready (at_file V start) (program (files start)) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None -> cursors ->
  safe_execution files locate units relocate V L start first.
Proof.
  intros Good Free Place Linked Ok Inv (Space & Overflow & Dynamic) Entry Fixed Outside Start.
  pose proof (DirectManifest.environments raw V providers Good Free) as Envs.
  refine (DirectPrefix.safe_by files locate units relocate V L start first (fun _ => true) sites _
    (fun i _ => Good i) Envs Place Linked Space _ _ Dynamic Entry Fixed Outside _ _).
  - split; [reflexivity|]. intros i _. split; intros; reflexivity.
  - intros i n b Row. change (DirectManifest.imports_at raw V providers i n = Some b) in Row.
    unfold DirectManifest.imports_at,DirectManifest.binding_at in Row. destruct (find_fn _ _); [discriminate|].
    destruct (DirectManifest.owner _ _); [|discriminate]. destruct (fast_object _ _) as [[tag x]|]; [|discriminate].
    destruct (find_fn _ _) as [[f|]|]; try discriminate. injection Row as <-. exists tag,x. now split.
  - intros j. exact (proj1 (forallb_forall _ _) Inv j (Ownership.full _ j)).
  - intros i D c p _ Here Called Ready Stack Label.
    exact (Start i D c p Here Called Ready Stack (Overflow i D c Called Here Ready) Label).
  - intros i D c Called Here Ready Stack. split; [exact (Overflow i D c Called Here Ready)|].
    exact (DirectManifest.owned_route raw units V providers locate relocate Linked Ok i D c).
Qed.

Variable library : id -> LibraryOffer.manifest.
Variable scope : id -> func -> bool.
Definition accepts i := match force_pieces (module_code_allocated (program (files i))) with
  | Some os => LibraryChoice.checks raw locate units relocate V providers library i (scope i) os
  | None => false end.
Definition checked := forallb accepts (Ownership.enumerate count).
(** The entry must lie in the checked scope. For each library call in
    that scope the runtime must stop with a permitted exception or
    return the same result and memory as the IR effect. *)
Definition grants := forall i D c, called i D c -> admitted (W i D) i c ->
  ready (W i D) (program (files i)) c -> scope i (call_function c) = true /\
  LibraryChoice.grants raw locate relocate V providers library i D c (scope i).

Theorem safe :
  (forall w i c, sites w i c -> ImagePolicy.selected_sites files locate relocate w i c) ->
  (forall i, built (files i)) -> (forall i, ge_free (env (raw i)) = free_res) ->
  placed files locate units relocate -> image_linked files locate units relocate -> direct_services files locate V ->
  DirectManifest.providers_ok raw units V providers = true -> DirectSafety.inventory raw V providers first = true ->
  DirectSafety.resources_for raw units V providers locate relocate start first sites -> grants ->
  ImageAdmission.entry_with files sites (at_file V start) start first -> ready (at_file V start) (program (files start)) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None -> checked = true ->
  safe_execution files locate units relocate V L start first.
Proof.
  intros Use Good Free Place Linked Services Ok Inv Resources Grants Entry Fixed Outside Check.
  refine (safe_by Good Free Place Linked Ok Inv Resources Entry Fixed Outside _).
  pose proof (DirectManifest.environments raw V providers Good Free) as Envs.
  intros i D c p Here Called Ready Stack Overflow Label.
  destruct (Grants i D c Called Here Ready) as [Selected Grant].
  pose proof (proj1 (forallb_forall _ _) Check i (Ownership.full _ i)) as Test. unfold accepts in Test.
  destruct (force_pieces _) as [os|] eqn:Build; [|discriminate].
  exact (LibraryChoice.start raw locate units relocate V providers library i D c (scope i) os p Good Linked
    Ok Stack Overflow Grant (Services i) Envs Build Test Selected
    (proj1 Here) (proj1 (proj2 (proj2 Here))) (Use _ _ _ (proj2 (proj2 (proj2 Here)))) Ready Label).
Qed.
End Direct.
