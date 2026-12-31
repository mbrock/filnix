(** A caller that entered through a variadic [[fast-generic-convention|adapter]] has no incoming
    stack arguments. We restore the stack according to the caller's
    entry convention, even when the child has a different signature. *)
From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Amd64Procedure Amd64File SelectTerms SelectRep SelectRuntime SelectContext
  SelectFramedSafety SelectImport SelectCrossProtect SelectIndirectLink SelectRetained.
From Backend Require MissScan.
From Backend Require LinkedIR LinkedRows History Ledger ExitHistory ThroughPacket PacketRoot BufferedOrigin ColdOrigin.
Import ListNotations.
Section Return.
Variable L : LinkedIR.links.
Local Abbreviation E := (LinkedIR.E_link L).
Variable w : world.

Theorem through md origin inner F thread D src dst site j v o t m args :
  LinkedRows.environments L -> L src (site_name site) = Some (dst,call_function inner) ->
  fn_name (call_function inner) = site_name site -> find_fn dst (site_name site) = Some (Semantics.Defined (call_function inner)) ->
  fn_ret (call_function inner) = Abi.result_ret (site_result site) ->
  indirect_call_conv (call_function inner) (site_result site) (site_args site) (call_arguments inner) =
    Some (Converted (firstn (length (fn_params (call_function inner))) (call_arguments inner)) None) ->
  BufferedOrigin.source w md origin BufferedOrigin.ordinary ->
  stack_space w (BufferedOrigin.lender origin) -> slots_at (BufferedOrigin.lender origin) v ->
  outer F = call_machine origin -> loan F = BufferedOrigin.lent origin -> valid_context w F inner -> entered_generic F w inner args ->
  surviving (call_machine origin) (call_machine inner) -> registered_generic w thread inner F D ->
  ExitHistory.trace w E m (call_memory inner) -> Ledger.account w (call_memory inner) t ->
  PacketRoot.generic_file_result E (rebind w D) dst inner j v o t ->
  PacketRoot.packet_delivery E (fun K => returned_slots (rebind w D) F inner v K t) F (rebind w D) dst inner j v o t /\
  LinkedIR.accepted E src site (call_arguments inner) (call_memory inner) o t /\
  History.paid w (call_memory inner) t /\ ExitHistory.trace w E m t.
Proof.
  intros Envs Link Name Found Sig Conv Ready Space Slots Base Loan Context Enter Survive Reg Before Account Given.
  pose proof (entry_frames _ _ _ (MissScan.preserve w md origin _ Ready)) as Roots.
  unfold BufferedOrigin.lender in Space,Slots. unfold BufferedOrigin.lent in Loan.
  destruct (BufferedOrigin.buffered origin).
  - exact (ThroughPacket.through_by L w (PacketTransfer.physical origin) inner F thread D src dst site j v o t m args
      Envs Link Name Found Sig Conv Roots Space Slots Base Loan Context Enter Survive Reg Before Account Given).
  - exact (ThroughPacket.through_by L w origin inner F thread D src dst site j v o t m args
      Envs Link Name Found Sig Conv Roots Space Slots Base Loan Context Enter Survive Reg Before Account Given).
Qed.
End Return.
Print Assumptions through.
