(** When a variadic function returns, its caller needs the result and
    the stack space back. If the adapter left the fixed arguments
    unchanged, the same execution justifies both parts of the return. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Amd64Procedure Amd64File SelectTerms SelectRep SelectRuntime SelectContext
  SelectFramedSafety SelectImport SelectCrossProtect SelectIndirectLink SelectRetained.
From Backend Require LinkedIR LinkedRows LinkedExact History Ledger ExitHistory ThroughExit PacketRoot Pointwise.
Import ListNotations.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Return.
Variable L : LinkedIR.links.
Variable w : world.

Definition closes (E : OpenIR.effect) := forall ge s xs m o t dst f,
  L ge (site_name s) = Some (dst,f) -> fn_name f = site_name s ->
  find_fn dst (site_name s) = Some (Semantics.Defined f) ->
  LinkedIR.crossing E dst f s xs m o t -> E ge s xs m o t.

Theorem through_effect E (Erase : LinkedIR.includes E (LinkedIR.E_link_roots extra L)) (Close : closes E)
    origin inner F thread D src dst site j v o t m args :
  LinkedRows.environments L -> L src (site_name site) = Some (dst,call_function inner) ->
  fn_name (call_function inner) = site_name site -> find_fn dst (site_name site) = Some (Semantics.Defined (call_function inner)) ->
  fn_ret (call_function inner) = Abi.result_ret (site_result site) ->
  indirect_call_conv (call_function inner) (site_result site) (site_args site) (call_arguments inner) =
    Some (Converted (firstn (length (fn_params (call_function inner))) (call_arguments inner)) None) ->
  (exists K, caller_roots w K (call_machine origin) (call_memory origin)) -> stack_space w origin -> slots_at origin v ->
  outer F = call_machine origin -> loan F = lent origin -> valid_context w F inner -> entered_generic F w inner args ->
  surviving (call_machine origin) (call_machine inner) -> registered_generic w thread inner F D ->
  ExitHistory.trace w E m (call_memory inner) -> Ledger.account w (call_memory inner) t ->
  PacketRoot.generic_file_result E (rebind w D) dst inner j v o t ->
  PacketRoot.packet_delivery E (fun K => returned_slots (rebind w D) F inner v K t) F (rebind w D) dst inner j v o t /\
  LinkedIR.accepted E src site (call_arguments inner) (call_memory inner) o t /\
  History.paid w (call_memory inner) t /\ ExitHistory.trace w E m t.
Proof.
  intros Envs Link Name Found Sig Conv Ready Space Slots Base Loan Context Enter Survive Reg Before Account Given.
  split; [exact (Pointwise.restore_at_by E w origin inner F thread D dst j v o t args Ready Space Slots
    Base Loan Context Enter Survive Reg Given)|].
  destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bytes & _ & Empty & _).
  destruct Given as [(fr & fuel & ir & K & ro & arr & Frame & Neg & Path & Stack & Final & _ & Clean & _) [Fit Typed]].
  assert (Effect : E src site (call_arguments inner) (call_memory inner) o t).
  { refine (Close _ _ _ _ _ _ _ _ Link Name Found _).
    apply (proj2 (LinkedExact.identity_prefix E dst (call_function inner) site (call_arguments inner)
      (call_memory inner) o t Sig Conv)).
    exists fr,fuel,ir,o. split; [exact Frame|]. split; [exact Neg|]. split; [exact Path|].
    split; [exact Stack|]. split; [exact Final|]. split; [exact Clean|].
    destruct (Typed _ Sig) as [ys Packet]. destruct (site_result site),o; try contradiction; reflexivity. }
  pose proof (LinkedRows.E_link_boundary_roots extra _ _ _ _ _ _ _ Envs (Erase _ _ _ _ _ _ Effect) Bytes Empty Fit (Typed _ Sig)) as Bound.
  assert (Accepted : LinkedIR.accepted E src site (call_arguments inner) (call_memory inner) o t)
    by exact (conj Effect (fun _ => Bound)).
  pose proof (ThroughExit.refund w _ t [] t Account eq_refl (LinkedIR.lifetimes _ _ _ _ Bound)) as Paid.
  exact (conj Accepted (conj Paid (ExitHistory.returned w E _ _ _ _ _ _ _ Before Accepted Paid))).
Qed.

Local Abbreviation E := (LinkedIR.E_link_roots extra L).
Definition through_by := through_effect E (fun _ _ _ _ _ _ h => h) (LinkedIR.compiled_return_roots extra L).
Theorem through md origin inner F thread D src dst site j v o t m args :
  LinkedRows.environments L -> L src (site_name site) = Some (dst,call_function inner) ->
  fn_name (call_function inner) = site_name site -> find_fn dst (site_name site) = Some (Semantics.Defined (call_function inner)) ->
  fn_ret (call_function inner) = Abi.result_ret (site_result site) ->
  indirect_call_conv (call_function inner) (site_result site) (site_args site) (call_arguments inner) =
    Some (Converted (firstn (length (fn_params (call_function inner))) (call_arguments inner)) None) ->
  ready w md origin -> stack_space w origin -> slots_at origin v ->
  outer F = call_machine origin -> loan F = lent origin -> valid_context w F inner -> entered_generic F w inner args ->
  surviving (call_machine origin) (call_machine inner) -> registered_generic w thread inner F D ->
  ExitHistory.trace w E m (call_memory inner) -> Ledger.account w (call_memory inner) t ->
  PacketRoot.generic_file_result E (rebind w D) dst inner j v o t ->
  PacketRoot.packet_delivery E (fun K => returned_slots (rebind w D) F inner v K t) F (rebind w D) dst inner j v o t /\
  LinkedIR.accepted E src site (call_arguments inner) (call_memory inner) o t /\
  History.paid w (call_memory inner) t /\ ExitHistory.trace w E m t.
Proof.
  intros Envs Link Name Found Sig Conv Ready.
  exact (through_by origin inner F thread D src dst site j v o t m args Envs Link Name Found Sig Conv
    (entry_frames _ _ _ (fixed_preservation _ _ _ Ready))).
Qed.
End Return.
End PrivateRoots.
