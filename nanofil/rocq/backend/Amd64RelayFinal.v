(** We connect the result of the check passes to
    the compiler that reads unchecked terms. All
    four modes that combine forwarding with half
    checks produce exactly the same loop. The
    number of remaining checks no longer depends
    on the length of the list of stores. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast.
From Backend Require Import CheckReuse CheckRenew Checks HalfCheck Compile Regs Amd64Compiled Amd64Patch Amd64Overlay Amd64OverlayValid
  Amd64OverlayRenew Amd64TwinWords Amd64TwinValid Amd64TwinReuse
  Amd64CopyLoop Amd64Relay Amd64RelayNames Amd64RelayDistance Amd64RelayReuse Amd64RelayIndex Amd64RelayRenew Amd64RelaySecond
  Amd64TwinNarrow Amd64RelayNarrow Amd64RelayPre.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition narrows mode :=
  match mode with
  | CMCombined | CMHull | CMGetter | CMExtended => True
  | _ => False
  end.

Lemma relay_combined mode dist d ws :
  forwards mode -> nonlocal_renewal dist -> -2147483648 <= d <= 2147483647 ->
  combined_module mode dist (relay_inserted d ws) = relay_final d ws.
Proof.
  intros Mode Dist Fits. unfold combined_module.
  rewrite forwarded_relay by assumption.
  unfold half_checks_module. cbn [map half_checks_item].
  now rewrite relay_half.
Qed.

Lemma optimized_relay mode d ws :
  narrows mode -> -2147483648 <= d <= 2147483647 ->
  relay_optimized mode d ws = relay_final d ws.
Proof.
  intros Mode Fits. destruct mode; try contradiction.
  all: cbn [relay_optimized checks_module]; apply relay_combined;
       unfold forwards, nonlocal_renewal; auto.
Qed.

Theorem final_relay mode d ws :
  narrows mode -> -2147483648 <= d <= 2147483647 ->
  let src := relay_source d ws in
  let md := relay_final d ws in
  final_module mode src = Some md /\
  valid md = Some true /\
  compile_allocated_checks mode src = Pieces (module_code_allocated md).
Proof.
  intros Mode Fits. pose proof (relay_pipeline mode d ws) as Out.
  cbn beta zeta in Out. now rewrite (optimized_relay _ _ _ Mode Fits) in Out.
Qed.

Definition relay_loops md :=
  exists d ws, -2147483648 <= d <= 2147483647 /\ md = relay_final d ws.

Theorem relay_final_valid md : relay_loops md -> valid md = Some true.
Proof.
  intros (d & ws & Fits & ->). exact (proj1 (proj2 (final_relay CMCombined d ws I Fits))).
Qed.

Example later_checks_removed :
  let src := relay_source 1 [Base;Derived;Base] in
  final_module CMCombined src = Some (relay_final 1 [Base;Derived;Base]) /\
  final_module CMReference src <> final_module CMCombined src /\
  valid (relay_module 1 [Base;Derived;Base]) = Some true.
Proof. vm_compute. split; [reflexivity|]. split; [discriminate|reflexivity]. Qed.
