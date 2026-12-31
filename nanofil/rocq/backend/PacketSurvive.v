(** The adapter may change its own stack but must preserve the saved
    frame. We check the words that the collector follows after the return. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  SelectStack SelectMap SelectFramedSafety FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime
  PacketPlacement PacketSpace PacketLinks PacketFirst PacketStates PacketFacts PacketScan.
From Backend Require PacketRoot SelectLibrary SelectIndirectLink.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import PacketTrace PacketIR.
From Backend Require SelectRetained.
From Backend Require Import PacketHeld.
Lemma survives base s : frame_ok base -> top base = 132376 -> frame_ok s -> SelectRetained.surviving base s.
Proof.
  intros Base Top Ok a o Path. unfold linked_frame,saved_origin in Path. rewrite Top in Path.
  change (frame_chain base 132376 (word_at base 132384) a o) in Path.
  rewrite (proj1 (proj2 (proj2 (proj2 Base)))) in Path. destruct (only_frame _ _ _ Base Path) as [-> ->].
  destruct Ok as (_ & _ & H & O & _). destruct Base as (Fix & _ & H' & O' & _).
  split; [congruence|]. split; [change (word_at s 132384 = word_at base 132384); congruence|].
  intros q0 (i & (_ & _ & Bad) & _).
  assert (Origin : word_at base 12672 = 11968) by exact (proj2 (read_fixed base 12672 Fix ltac:(lia) ltac:(lia))).
  assert (Read : forall d, 0 <= d <= 40 -> read_at S32 (bytes base) (11968+d) = read_at S32 PacketImage.image (11968+d)).
  { intros d I. apply read_at_agree. intros j J. apply Fix. change (0 <= j < 4) in J. lia. }
  rewrite Origin,!Read in Bad by lia. change (1 - 0 - 0 <= i < 1 - 0) in Bad. lia.
Qed.
Lemma top_start : top start = 132376.
Proof. vm_compute; reflexivity. Qed.
Lemma holds s K ro arr : frame_ok s -> same_stack s = true -> typed D' W K t ro s -> separated D' K t arr s ->
  SelectRetained.holds D' W child t s K ro arr.
Proof.
  intros Ok Same Typed Sep. constructor; try assumption.
  - apply same_frame; [exact Same|exact (proj1 (proj2 Ok))].
  - exact (survives _ _ frame_start top_start Ok).
  - intros i Bad. contradiction.
  - intros b Bad. contradiction.
  - intros kind i Bad. contradiction.
Qed.
