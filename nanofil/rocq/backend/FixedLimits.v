(** A variadic caller has no fixed entry certificate. Its stack
    mapping and the bound on its thread record still give a nested
    call the same address bounds as a fixed caller. *)
From Stdlib Require Import ZArith Lia.
From Backend Require Import Amd64Machine Amd64Word Amd64AuditWorld SelectRep SelectRuntime
  SelectTerms Gimso SelectContext SelectAdmission SelectCrossStack.
From Backend Require ImageOrigin PacketRoot OriginLimits BufferedOrigin.
From Backend Require FixedSender.
Local Open Scope Z_scope.

Lemma limits w md rt o how F c :
  let base := call_machine o in let s := call_machine c in
  FixedSender.ready w md o how -> honest w rt -> entered F w c ->
  outer F = base -> loan F = BufferedOrigin.lent o ->
  stack base + 8 <= size_modulus S64 /\ tls base + 24 <= size_modulus S64 /\
  0 <= limit base - stack_slack /\
  (tls base + 24 <= limit base - stack_slack \/ stack base + 8 <= tls base) /\
  forall x, limit base - stack_slack <= x < stack base + 8 \/ tls base <= x < tls base + 24 -> mapped s x = true.
Proof.
  intros base s Ready Honest Entry Base Loan.
  destruct (FixedSender.cases _ _ _ _ Ready) as [[Old Eq]|Fixed].
  - rewrite Eq in Loan. exact (OriginLimits.limits _ _ _ _ _ _ Old Honest Entry Base Loan).
  - destruct (FixedSender.bounds _ _ _ _ Fixed) as (Top & [TLS _] & Low & Sep & Map).
    split; [exact Top|]. split; [fold base in TLS; lia|]. split; [exact Low|]. split; [exact Sep|].
    intros x X. destruct (Map x X) as [L M]. destruct Entry as (_ & _ & _ & Back & _).
    unfold s. rewrite Back; [now rewrite Base|now rewrite Loan].
Qed.
