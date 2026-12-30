(** Each file has its own names for the data that a call may read.
    We check the names and frame records once at the root. At each
    reachable entry we use those checks to start the instruction proof. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64File Gimso SelectRep SelectRuntime SelectTerms
  SelectCrossEdge SelectImport FunctionImage ImageViews Amd64Compiled Regs.
From Backend Require LinkedIR LinkedRows SelectReturn PacketRoot ImageEnter Ownership ImageAdmission ImagePolicy.
From Backend Require DirectSelect DirectPrefix DirectPolicy DirectEntry DirectInventory DirectCheck DirectManifest.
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
Let called := ImageEnter.called files locate units relocate V L start first.
Let W := active_world V.
Definition inventory := forallb (fun j => DirectEntry.check V first j (program (files j))) (Ownership.enumerate count).

(** Two IR calls can put the same words in the argument registers. The
    runtime must meet these obligations for every explanation of an entry
    that the machine reaches. A strictly lower stack pointer distinguishes
    nested calls from the initial call. *)
Definition resources_for (sites : world -> id -> function_call -> Prop) := PacketRoot.stack_space (at_file V start) first /\
  (forall i D c, called i D c -> ImageAdmission.entry_with files sites (W i D) i c -> ready (W i D) (program (files i)) c ->
    PacketRoot.overflow_backed (W i D) c) /\
  forall i D c, called i D c -> (stack (call_machine c) < stack (call_machine first))%Z ->
    DirectInventory.pending (W i D) (program (files i)) c /\ local_requirements (W i D) (program (files i)) c /\
    honest (W i D) (rt (files i)) /\ sites (W i D) i c.
Definition resources := resources_for (image_sites files locate relocate).

Theorem safe (sites : world -> id -> function_call -> Prop) :
  (forall w i c, sites w i c -> ImagePolicy.selected_sites files locate relocate w i c) ->
  (forall i, built (files i)) -> (forall i, ge_free (env (raw i)) = free_res) ->
  placed files locate units relocate -> image_linked files locate units relocate -> direct_services files locate V ->
  DirectManifest.check raw units V providers = true -> inventory = true -> resources_for sites ->
  ImageAdmission.entry_with files sites (at_file V start) start first -> ready (at_file V start) (program (files start)) first ->
  locate (SelectReturn.caller_pc (call_machine first)) = None -> checked files units V = true ->
  safe_execution files locate units relocate V L start first.
Proof.
  intros Use Good Free Place Linked Services Ok Inv (Space & Overflow & Dynamic) Entry Fixed Outside Check.
  pose proof (DirectManifest.environments raw V providers Good Free) as Envs.
  assert (Links : forall i D c, called i D c -> ImageAdmission.entry_with files sites (W i D) i c ->
    ready (W i D) (program (files i)) c -> PacketRoot.stack_space (W i D) c -> DirectPolicy.links files units V L i D c).
  { intros i D c Called Here Ready Stack. split; [exact (DirectManifest.rows raw units V providers Ok i D)|].
    split; [exact Stack|]. split; [exact (Overflow i D c Called Here Ready)|].
    exact (DirectManifest.route raw units V providers Ok locate relocate Linked i D c). }
  refine (DirectPrefix.safe files locate units relocate V L start first (fun _ => true) sites _
    (fun i _ => Good i) Envs Place Linked Space Links _ _ Dynamic Entry Fixed Outside _).
  - split; [reflexivity|]. intros i _. split; intros; reflexivity.
  - intros i n b Row. change (DirectManifest.imports_at raw V providers i n = Some b) in Row.
    unfold DirectManifest.imports_at,DirectManifest.binding_at in Row. destruct (find_fn _ _); [discriminate|].
    destruct (DirectManifest.owner _ _); [|discriminate]. destruct (fast_object _ _) as [[tag x]|]; [|discriminate].
    destruct (find_fn _ _) as [[f|]|]; try discriminate. injection Row as <-. exists tag,x. now split.
  - intros j. exact (proj1 (forallb_forall _ _) Inv j (Ownership.full _ j)).
  - intros i D c p _ Here Called Ready Stack Label.
    pose proof (proj1 (forallb_forall _ _) Check i (Ownership.full _ i)) as Test. unfold accepts in Test.
    destruct (force_pieces _) as [os|] eqn:Build; [|discriminate].
    destruct (DirectCheck.admitted files units V i D os _ (proj1 (proj1 (ready_at _ _ _ Ready))) Test) as (s & Cases & Admit).
    exact (DirectSelect.start files locate units relocate V L i D c s os p Good Linked
      (Links i D c Called Here Ready Stack) (Services i) Envs Build Cases Admit
      (proj1 Here) (proj1 (proj2 (proj2 Here))) (Use _ _ _ (proj2 (proj2 (proj2 Here)))) Ready Label).
Qed.
End Direct.
