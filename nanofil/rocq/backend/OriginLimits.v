(** A variadic caller has no fixed entry certificate. Its stack
    mapping and the bound on its thread record still give a nested
    call the same address bounds as a fixed caller. *)
From Stdlib Require Import ZArith Lia.
From Backend Require Import Amd64Machine Amd64Word Amd64AuditWorld SelectRep SelectRuntime
  SelectTerms Gimso SelectContext SelectAdmission SelectCrossStack.
From Backend Require ImageOrigin PacketRoot.
Local Open Scope Z_scope.

Lemma limits w md rt o F c :
  let base := call_machine o in let s := call_machine c in
  ImageOrigin.source w md o -> honest w rt -> entered F w c ->
  outer F = base -> loan F = ImageOrigin.lent o ->
  stack base + 8 <= size_modulus S64 /\ tls base + 24 <= size_modulus S64 /\
  0 <= limit base - stack_slack /\
  (tls base + 24 <= limit base - stack_slack \/ stack base + 8 <= tls base) /\
  forall x, limit base - stack_slack <= x < stack base + 8 \/ tls base <= x < tls base + 24 -> mapped s x = true.
Proof.
  intros base s Ready Honest Entry Base Loan.
  unfold ImageOrigin.source in Ready. unfold ImageOrigin.lent in Loan.
  destruct (PacketRoot.adapter o) eqn:Adapter.
  - destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
      (_ & _ & _ & _ & _ & _ & _ & _ & _ & Top & _ & args & pl & rc & K & ro & _ & _ & _ & _ & (Low & Sep & Map) & _).
    pose proof (proj1 (PacketRoot.Generic.initial_cc _ _ _ Ready)) as TLS.
    split; [exact Top|]. split; [fold base in TLS; lia|]. split; [exact Low|]. split; [exact Sep|].
    intros x X. destruct Entry as (_ & _ & _ & Back & _). unfold s. rewrite Back; [rewrite Base; exact (Map x X)|].
    rewrite Loan. unfold PacketRoot.lent,PacketRoot.stack_end. rewrite Adapter,Z.mul_0_r,Z.add_0_r.
    destruct X; [now left|right; now left].
  - destruct (ready_entered _ _ _ _ Honest Ready) as (_ & Outer & _).
    rewrite <- Base. exact (SelectCrossStack.limits _ _ _ Entry _ _ _ Outer Base Loan).
Qed.
