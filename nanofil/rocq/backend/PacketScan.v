(** The collector follows a saved link to the sender's frame. We check
    its [[origin]] and the argument cells at the call to the adapter. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Amd64StaticUsesLines Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  SelectStack SelectMap SelectMapOrigin SelectFramedSafety
  FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime PacketPlacement PacketSpace PacketLinks PacketFirst PacketStates.
From Backend Require PacketRoot SelectCrossMap SelectInv SelectRetained SelectGenericSend SelectIndirectLink.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition frame_ok v := fixed v /\ (forall x, mapped v x = true) /\
  word_at v 132376 = 0 /\ word_at v 132384 = 12672 /\ word_at v 132392 = 0.
Lemma frame_start : frame_ok start.
Proof. split; [exact fixed_start|]. split; [intro; reflexivity|vm_compute; easy]. Qed.
Lemma only_frame v p0 o : frame_ok v -> frame_chain v 132376 12672 p0 o -> p0 = 132376 /\ o = 12672.
Proof. intros (_ & _ & Zero & _) Path. induction Path as [NZ|a b Path [-> _] NZ]; [now split|contradiction]. Qed.
Lemma callers D base v : frame_ok v -> stack base >= 132392 \/ base = start -> SelectInv.callers_linked (rebind shared D) base start v.
Proof.
  intros Ok Base. unfold SelectInv.callers_linked. cbn zeta. intros a o. change (top_link start start) with 132376. change (132376+8) with 132384. rewrite (proj1 (proj2 (proj2 (proj2 Ok)))).
  intro Path. destruct (only_frame _ _ _ Ok Path) as [-> ->]. destruct Ok as (Fix & Map & Z & _).
  split; [vm_compute; easy|]. split; [right; vm_compute; easy|].
  split; [exists (Some ("sender","c")); left; rewrite (proj2 (read_fixed v 12672 Fix ltac:(lia) ltac:(lia))); reflexivity|].
  split; [|contradiction]. destruct Base as [Bound| ->]; [left; lia|right].
  change (frame_chain start 132376 12672 132376 12672). constructor; discriminate.
Qed.
Lemma scan D base v K mem : frame_ok v -> tls base = 128 -> top_link base v = 132376 ->
    context_slots (rebind shared D) base K mem v 132064.
Proof.
  intros Ok TLS Top. destruct Ok as (Fix & M & Z & O & Root).
  unfold context_slots. cbn zeta. rewrite Top. change (132376+8) with 132384. rewrite O,TLS.
  assert (Read : forall z a, 2048 <= a -> a+Z.of_nat (size_bytes z) <= 45000 -> read_at z (bytes v) a = read_at z PacketImage.image a).
  { intros z a L H. apply read_at_agree. intros i I. apply Fix. lia. }
  assert (Origin : word_at v 12672 = 11968) by exact (proj2 (read_fixed v 12672 Fix ltac:(lia) ltac:(lia))).
  assert (C : read_at S32 (bytes v) (11968+16) = 1 /\ read_at S32 (bytes v) (11968+36) = 0 /\ read_at S32 (bytes v) (11968+40) = 0)
    by (rewrite !Read by (vm_compute; easy); repeat split).
  destruct C as (R & N & A0).
  assert (No : forall i, ~ aux_index v 11968 i) by (unfold aux_index; cbn zeta; rewrite R,N,A0; lia).
  assert (Mapped : forall z x, accessible z x v = true) by (intros; apply all_mapped_spec; intros; apply M).
  split; [split; [exists [132376]; split; [reflexivity|split; [discriminate|exact Z]]|]|split; [|split]].
  all: intros a o Path; destruct (only_frame _ _ _ (conj Fix (conj M (conj Z (conj O Root)))) Path) as [-> ->];
    unfold frame_map,ordinary; cbn zeta; rewrite Origin.
  - split; [lia|]. split; [apply Mapped|]. split; [apply Mapped|]. split.
    + unfold frame_apart_at,cc_at,ordinary. cbn zeta. rewrite R,N,A0. intuition lia.
    + split; [discriminate|]. split; [apply Mapped|]. split; [exists (Some ("sender","c")); now left|].
      do 3 (split; [apply Mapped|]). rewrite R,N,A0. split; [lia|intros; apply Mapped].
  - rewrite R,N,A0. intros i I. replace i with 0 by lia. left. exact Root.
  - rewrite R,A0. split; [lia|intros i Bad; contradiction (No i)].
  - intros i Bad. contradiction (No i).
Qed.
Lemma retained_start : retained shared input m start (kept F) (readonly F) (arrays F).
Proof.
  constructor.
  - split; [intros x _; reflexivity|]. split; [exact fixed_start|left; vm_compute; easy].
  - split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - intros g Bad. contradiction.
  - intros v Map Change. constructor; intros; contradiction.
  - intros n g flag. discriminate.
  - intros x P b obj Bad. contradiction.
  - split; [intros lw b flag|intros lw n]; intros (d & r & a & Bad & _); contradiction.
  - intros x X. exact (fixed_start x (metadata_range empty_frame _ X)).
Qed.
Lemma one_row : SelectCrossMap.rows shared md input start (top start).
Proof.
  assert (Plan : exists pl rc, lower_function (module_symbols md) sender = Some pl /\
    allocated_context (module_symbols md) sender pl = Some rc /\
    frame_link rc input = 132376 /\ at_slot input (SelectRep.depth rc) = 132368).
  { eexists. eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. repeat split. }
  destruct Plan as (pl & rc & Lower & Ctx & Link & Floor).
  replace (top start) with (frame_link rc input) by (rewrite Link; vm_compute; reflexivity).
  eapply SelectCrossMap.local; [now left|exact Lower|exact Ctx|rewrite Link; discriminate| | |lia|].
  - eapply loaded_origin; [exact first_ready|exact (linked_origins _ _ (runtime_ok empty_frame src ltac:(intros x Bad; contradiction)))|
      exact (metadata_intact _ _ _ _ _ _ _ retained_start)|now left|exact Lower|right; now left|].
    rewrite Link. vm_compute; reflexivity.
  - rewrite Floor. vm_compute; discriminate.
  - rewrite Link. replace (word_at start 132376) with (top input) by (vm_compute; reflexivity). constructor.
Qed.
Lemma packet_at_start w K ro : SelectGenericSend.packet_at child (home_lower w K m ro start) start 0 args xs.
Proof.
  do 9 (split; [exists 0,0; split; [vm_compute; easy|split; [reflexivity|apply zero_lower]]|]). exact I.
Qed.
