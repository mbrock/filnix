(** The stack must stay clear of the heap even when the call saves more
    arguments than the body names. We bound both regions for each entry into
    the example. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime PacketPlacement.
From Backend Require PacketRoot.
Import ListNotations.
Local Open Scope Z_scope.
Lemma initial : history input m.
Proof. split; [intros x _; reflexivity|]. split; [intros x _; now split|left; now split]. Qed.
Lemma floor s : 0 <= limit s-stack_slack -> limit s-stack_slack+8 <= stack s ->
  (forall v t mem, history v mem -> private_change s v t -> history t mem) -> above s.
Proof.
  intros Low Room Stable.
  assert (Away : forall x, 0 <= x < 128 -> ~ (limit s-stack_slack <= x < stack s \/ tls s+16 <= x < tls s+24)).
  { intros x I Bad. set (v := mkMachine (regs input) (flags input) (bytes input) (fun y => negb (y =? x))).
    assert (Change : private_change s input v).
    { intros y Outside. split; [reflexivity|]. change (negb (y =? x) = true). destruct (Z.eqb_spec y x) as [->|]; [tauto|reflexivity]. }
    pose proof (proj1 (Stable input v m initial Change) x I) as Map.
    change (negb (x =? x) = true) in Map. rewrite Z.eqb_refl in Map. discriminate. }
  pose proof (Away (limit s-stack_slack)). pose proof (Away (tls s+16)).
  pose proof (get_reg_range S64 RDI s). unfold above,tls in *. lia.
Qed.
Lemma fixed_floor D md0 c : ready (rebind shared D) md0 c -> above (call_machine c).
Proof.
  intro R. destruct (proj2 (proj1 (initial_call _ _ _ R))) as (spec & w & _ & _ & _ & E & (_ & _ & Room & Low & _) & _).
  apply floor; [rewrite E; exact Low|rewrite E; exact Room|].
  intros. eapply (proj1 (private_stable _ _ _ R _ _ _ H H0)).
Qed.
Definition admissible D i c := ready (rebind shared D) (program (pair i)) c \/
  PacketRoot.Generic.ready (rebind shared D) (program (pair i)) c.
Lemma bounds D i c : admissible D i c -> above (call_machine c) /\ high D /\
  PacketRoot.stack_end c = stack (call_machine c)+8.
Proof.
  intros [R|R].
  - pose proof (fixed_floor _ _ _ R) as A. split; [exact A|]. split.
    + destruct (registered_confined _ _ _ R) as (thread & _ & C). intros x P. specialize (C x P). unfold above in A. lia.
    + destruct (proj1 (initial_call _ _ _ R)) as (Member & spec & w & _ & _ & _ & _ & _ & Fix).
      destruct (either_file i) as [->| ->]; destruct Member as [E|[]]; injection E as Eq;
        rewrite <- Eq in Fix; [|discriminate].
      unfold PacketRoot.stack_end,PacketRoot.adapter. rewrite <- Eq.
      change (stack (call_machine c)+8+8*0 = stack (call_machine c)+8). lia.
  - destruct (PacketRoot.Generic.initial_call _ _ _ R) as
      (_ & Adapter & _ & _ & _ & _ & _ & _ & _ & _ & Room & args & pl & rc & K & ro & _ & _ & _ & _ & [Low _] & _).
    assert (A : above (call_machine c)).
    { apply floor; [exact Low|exact Room|]. intros. exact (proj1 (PacketRoot.Generic.private_stable _ _ _ R _ _ _ H H0)). }
    split; [exact A|]. split.
    + destruct (PacketRoot.Generic.registered_confined _ _ _ R) as (thread & _ & C). intros x P. specialize (C x P). unfold above in A. lia.
    + unfold PacketRoot.stack_end. rewrite Adapter. lia.
Qed.
Lemma stack_laws D i c : admissible D i c -> PacketRoot.stack_space (rebind shared D) c /\
    PacketRoot.overflow_backed (rebind shared D) c.
Proof.
  intro R. destruct (bounds _ _ _ R) as [[L _] [_ End]]. split.
  - intros v t Hist K ro arrays Heap Auth x I. split.
    + intros b r Keep F. destruct (stored _ _ _ _ _ _ _ Hist Heap Keep F) as [-> [-> Z]].
      split; [right; change (96 <= x); lia|]. split; [intros [NZ _]|intros a q (r' & _ & _ & NZ & _)]; contradiction.
    + split; [|intros (k & d & Held & _); contradiction (Auth k d Held)].
      intros lw cap (b & r & a & Keep & F & _ & NZ & _). exact (False_rect _ (NZ (proj2 (proj2 (stored _ _ _ _ _ _ _ Hist Heap Keep F))))).
  - intros v t _ x I. rewrite End in I. lia.
Qed.
