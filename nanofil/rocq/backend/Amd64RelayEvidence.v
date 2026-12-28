(** We ask what validation says about the bound
    that a relay's second guard may omit. Here
    the input can name either bound independently
    of the displacement. We recover the fact that
    justifies the omission from the evidence pass. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckReuse CheckRenew Amd64Patch Amd64Overlay Amd64OverlayValid
  Amd64OverlayRenew Amd64TwinWords Amd64TwinValid Amd64TwinReuse
  Amd64CopyLoop Amd64Relay Amd64RelayNames Amd64RelayDistance Amd64RelayReuse
  Amd64RelayIndex Amd64RelayFuse.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma relay_sources md d b ws doms :
  let s := stage_sources md (relay_stage d (second_check (Some b)) ws) doms in
  lookup (TAtom "chk0") (s_renews s) = Some (TAtom "p",0,8,1) /\
  sees_flight (s_once s) d.
Proof.
  unfold stage_sources. rewrite stage_no_jump by reflexivity.
  cbn [s_once s_renews].
  rewrite <- single_definitions_fast_eq, stage_definitions.
  unfold stage_once. rewrite single_definitions_fast_eq. repeat split.
Qed.

Lemma prior_for_relay md d b ws doms rest live out :
  -2^63 <= d < 2^63 ->
  let s := stage_sources md (relay_stage d (second_check (Some b)) ws) doms in
  checked_inst_rest s (second_check (Some b)) rest live = Some out ->
  half_known b 0 8 d 0 8 = true.
Proof.
  intros Fits s. destruct (relay_sources md d b ws doms) as [Source Flight].
  fold s in Source, Flight.
  destruct (flight_distances _ _ Flight Fits) as (_ & Delta & _).
  cbn [second_check checked_inst_rest]. rewrite Source.
  cbn beta iota. cbn [operand] in Delta. rewrite Delta.
  destruct (half_known b 0 8 d 0 8); [reflexivity|discriminate].
Qed.

Theorem validated_relay_bound md d b ws :
  -2^63 <= d < 2^63 ->
  valid md = Some true -> module_checked md = true ->
  In (IFunc (relay_stage d (second_check (Some b)) ws)) md ->
  half_known b 0 8 d 0 8 = true.
Proof.
  intros Fits Valid Stage Member.
  destruct (validated_sources _ _ Valid Stage Member) as (doms & Pass).
  unfold evidence_pass in Pass.
  cbn [relay_stage relay_loop relay_trip fn_blocks fold_left b_insts] in Pass.
  change (checked_insts _ _ [] _) with (Some (@nil fact)) in Pass at 1.
  cbn beta iota zeta in Pass.
  match type of Pass with
  | context [checked_insts _ _ (relay_pair _ _ _ ++ copy_count) ?start] =>
    change start with (@nil fact) in Pass
  end.
  destruct (checked_insts _ _ _ _) as [out|] eqn:Walk; [|discriminate].
  set (s := stage_sources md (relay_stage d (second_check (Some b)) ws) doms).
  set (rest := relay_write Derived :: map relay_write ws ++ copy_count).
  set (live := [mkFact (TAtom "chk0") (operand Base) 0 8 Read 1]).
  change (checked_insts s (S (S (S (List.length rest)))) (second_check (Some b) :: rest) live =
          Some out) in Walk.
  cbn [checked_insts] in Walk.
  destruct (checked_inst_rest _ _ _ _) as [next|] eqn:Test; [|discriminate].
  exact (prior_for_relay md d b ws doms rest live next Fits Test).
Qed.


Theorem relay_justified d ws :
  -2147483648 <= d <= 2147483647 ->
  valid (relay_module d ws) = Some true -> justified_second d (relay_side d).
Proof.
  intros Fits Valid. unfold relay_side. destruct (d =? 0) eqn:Zero; [exact I|].
  eapply (validated_relay_bound _ d (other_bound d) ws); [lia|exact Valid|reflexivity|].
  unfold relay_module, relay_body, relay_proof. rewrite Zero. now left.
Qed.

(** Increasing the pointer lets the second check
    omit the lower comparison. Omitting the upper
    comparison instead fails validation. *)
Example wrong_relay_side :
  valid [IFunc (relay_stage 1 (second_check (Some Lower)) [Derived])] <> Some true.
Proof.
  intro Valid. pose proof (validated_relay_bound _ 1 Lower [Derived] ltac:(lia)
    Valid eq_refl (or_introl eq_refl)) as Bad. discriminate.
Qed.
