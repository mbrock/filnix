(** A private body can call a [[getter]] in the same file. The getter
    borrows the adapter's physical stack, but the runtime grants access
    only along a path from the public entry. We return to that path as
    soon as the getter returns its pointer. *)
From Backend Require BufferBody BufferedBase BufferedPins BufferedOrigin PacketTransfer BufferEntry
  LocalGetterFacts LocalGetterCall SelectGetterRun RootLoan ProviderLoan BufferedGetCore SelectRun.
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64File Amd64Labels Amd64AuditCompiler Amd64Compiled Amd64AuditRegisters Amd64AuditTransfer Located Gimso SelectTerms SelectRep
  SelectRuntime SelectRetained SelectDriver SelectGetterForm SelectGetterRoots SelectRouting SelectCold.
Import ListNotations.
Local Open Scope Z_scope.

Lemma physical w md c : BufferedBase.ready w md c -> LocalGetterFacts.facts w md (PacketTransfer.physical c).
Proof.
  intro R. destruct (BufferedBase.cases _ _ _ R) as [G|(h & _ & site & xs & (_ & _ & Label & Body & _) & _)].
  - exact (LocalGetterFacts.physical _ _ _ G).
  - constructor; [exact (BufferedBase.physical _ _ _ R)|exact (BufferedPins.away _ _ _ R)|exact (proj1 (BufferedBase.limits _ _ _ R))|].
    destruct (BufferBody.caches _ _ _ Body) as [Tables Cache]. split; [exact Tables|].
    intros n g flag Row x Range. destruct (Cache n g flag Row x Range) as [Away Reserved].
    split; [|exact Reserved]. intro Loan. apply Away,(BufferEntry.buffer_loan _ Label).
    change (limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8 + 8 * 0 \/ tls (call_machine c) <= x < tls (call_machine c) + 24 \/ cc (call_machine c) x) in Loan.
    now rewrite Z.mul_0_r,Z.add_0_r in Loan.
Qed.
Theorem local : BufferedGetCore.local.
Proof.
  intros E result w md os rt a ge mode c n Obj Route rep l pc u K ro arrays s line run
    Valid Built Labels Env H Ready [Out Support] Reach Call Size (Range & Align & Limit & Low & Sep & Map) Heap Roots Keep Next.
  fold s in Range,Low,Sep.
  set (d := PacketTransfer.physical c).
  set (path := RootLoan.restricted a mode c).
  assert (Services : services path w md d).
  { pose proof (proj1 Ready) as Test.
    unfold BufferedBase.support, BufferedOrigin.lender in Support. rewrite Test in Support.
    intros p x name v m Honest Comp Outside (Need & Prefix & Stay) At [Direct|(addr & Decode & Access & Bad & _)].
    - refine (Support p x name v m Honest Comp Outside _ At (or_introl Direct)).
      exact (service_here mode w c p v x (Prefix eq_refl eq_refl) At (Stay x At) Need).
    - contradiction. }
  destruct (SelectGetterRun.local_label w md os ge n Built Labels Obj) as (dst & Label & Bound).
  refine (RootLoan.transfer a mode E result ge (layout_of md) c (cuts os md) rep
    (LocalGetterCall.stop (cuts os md) pc) _ false l pc u _).
  - intros j Off. now apply orb_false_iff in Off as [Off _].
  - refine (LocalGetterCall.getter_call_run_by a d ge (layout_of md) path _ l pc u w md K ro arrays n
      (Route dst u Label Bound) Built Labels Env H (physical _ _ _ Ready) (conj Out Services)
      Obj (ProviderLoan.retained _ _ _ _ _ _ _ _ Heap) Roots _ Call Size _ _ Align _ (Map 8 _) (Map 16 _) _).
    + intros _ _. exact Reach.
    + change (16 <= stack u <= stack s). lia.
    + change (limit s - 16 <= stack u). lia.
    + change (stack s+8 <= tls s \/ tls s+24 <= stack u-16). lia.
    + now left.
    + right. now left.
    + intros t b cap K' ro' arr Lookup Intact Origin Free X Y Grow After Home.
      unfold LocalGetterCall.stop. rewrite Nat.eqb_refl,orb_true_r. apply SelectRun.leaf.
      apply Next. exists b,cap,K',ro',arr. exact (conj Lookup (conj Intact (conj Origin (conj Free
        (conj X (conj Y (conj Grow (conj After Home)))))))).
Qed.
