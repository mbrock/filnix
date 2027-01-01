(** A compiled [[getter]] calls the initialization helpers in the
    provider's file. Their stack loan still belongs to the caller.
    The runtime can validate the helper using a function in the
    provider, but that function cannot lend the caller's stack. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File Amd64ProcedureLoop
  Amd64GetterCold Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require BufferedOrigin DirectManifest DirectGrants NextChoice ImageCold ColdJoint ImageRoutes
  ImagePolicy SelectExternal StackWindow.
Import ListNotations.
Local Open Scope string_scope.

Section Locks.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable i j : id.
Variable D : footprint.
Variable c : function_call.
Let B := files j.
Let W := active_world V j D.
Let d := BufferedOrigin.lender c.

(** A data-only provider has no function to use with the ordinary
    grant. The runtime can supply validity directly in that case.
    The visit hands over [helper_input], which says that the provider
    holds the lock it releases and that the cache is clear of the
    caller's stack. *)
Definition locks q p u := forall log r key v m, depth log O ->
  reaches files locate relocate i d (into i p u j q :: log) j r v ->
  nth_error (code B) r = Some (ins0 "call" [plt key]) -> In key [begin_name;end_name] ->
  represents_memory W v m -> site (call_machine d) key v ->
  coherent v (lock_state W (bytes v) (tls (call_machine d))) -> helper_input W (call_machine d) key v ->
  (valid_call W key v /\ borrows W d key v) \/
  ((exists f, In (IFunc f) (program B)) /\
    (forall other, call_machine other = call_machine d -> borrows W other key v -> borrows W d key v)).

(** The linker excludes both local and cross-file destinations for
    these two names. One physical loan then covers both descriptions
    of the lender, even if the public entry received a packet. *)
Theorem pair q p u : built B -> image_linked files locate units relocate -> services_at files locate V j ->
  DirectGrants.guarded_grants files V first locate relocate -> DirectGrants.frame first (call_machine c) ->
  locks q p u -> ImageCold.permissions files locate relocate V D i d [begin_name;end_name] j q p u.
Proof.
  intros (_ & _ & Comp & _) Linked Services Grants Frame Allow log r key v m Depth Run Line Names Memory Site Lock Guard.
  specialize (Allow _ _ _ _ _ Depth Run Line Names Memory Site Lock Guard).
  assert (Helper : SelectExternal.runtime_name key = true) by (destruct Names as [<-|[<-|[]]]; reflexivity).
  pose proof (SelectExternal.compiled_external _ _ _ Comp Helper) as Local.
  pose proof (ImageRoutes.runtime files locate units relocate V j Linked Services r key v Line Local Helper) as Here.
  unfold ImagePolicy.leaves in Here.
  assert (Stay : foreign files locate relocate j (ins0 "call" [plt key]) v = None).
  { destruct (foreign _ _ _ _ _ _); [discriminate|reflexivity]. }
  assert (Granted : valid_call W key v /\ borrows W d key v).
  { destruct Allow as [Direct|[[f Member] Transfer]]; [exact Direct|].
    pose (witness := mkFunctionCall (call_label c) f (call_arguments c) (call_memory c) (call_machine d)).
    assert (Scan : In key (DirectGrants.names B (at_file V j))).
    { unfold DirectGrants.names. apply in_flat_map. exists (ins0 "call" [plt key]).
      split; [exact (nth_error_In _ _ Line)|]. destruct Names as [<-|[<-|[]]]; now left. }
    assert (Bound : DirectGrants.frame first (call_machine d)) by (unfold d; now rewrite StackWindow.machine_of_lender).
    destruct (Grants j witness key v m Local Stay Scan Bound Member Memory (or_introl Site) Lock Guard) as [Valid Loan].
    exact (conj Valid (Transfer witness eq_refl Loan)). }
  destruct Granted as [Valid Loan]. split; [exact Stay|]. split; [exact Valid|].
  split; [exact Loan|]. unfold d. now rewrite ColdJoint.lender.
Qed.
End Locks.
