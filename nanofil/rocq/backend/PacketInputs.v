(** The processor can choose different values for flags that an instruction
    leaves undefined. We check that each choice delivers the same arguments
    to the adapter. *)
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
From Backend Require Import PacketReplay SelectMapOrigin Amd64StaticUsesLines.
From Backend Require SelectInv SelectCrossMap SelectGenericSend.
Definition targetcall hs vs m0 := invoke binding vs m0 (before hs) k.
Lemma fixed_before hs : fixed (before hs).
Proof. apply checked; [apply saved_in|intros x; reflexivity]. Qed.
Lemma fixed_push hs : fixed (pushed hs).
Proof.
  intros x X. split; [|reflexivity]. transitivity (bytes (before hs) x); [|apply fixed_before; exact X].
  unfold pushed,push_address. cbn [bytes set_reg set_bytes]. apply write_bytes_outside.
  assert (Stack : stack (before hs) = 132064) by (vm_compute; reflexivity). rewrite Stack. change (x < 132056 \/ 132064 <= x). lia.
Qed.
Lemma ok_push hs : frame_ok (pushed hs).
Proof. split; [apply fixed_push|]. split; [intro; reflexivity|vm_compute; easy]. Qed.
Lemma ok_answer hs : frame_ok (answer hs).
Proof. split; [apply checked; [apply saved_out|intros x; reflexivity]|]. split; [intro; reflexivity|vm_compute; easy]. Qed.
Lemma head_push hs : top (pushed hs) = 132376.
Proof. vm_compute; reflexivity. Qed.
Lemma sp_push hs : stack (pushed hs) = 132056.
Proof. vm_compute; reflexivity. Qed.
Lemma caller hs D s : frame_ok s -> SelectInv.callers_linked (rebind shared D) input (pushed hs) s.
Proof.
  intro Ok. unfold SelectInv.callers_linked. cbn zeta.
  assert (H : top_link (pushed hs) (pushed hs) = 132376) by (vm_compute; reflexivity).
  assert (T : tls (pushed hs) = 128) by (vm_compute; reflexivity). rewrite H,T,sp_push.
  change (132376+8) with 132384. rewrite (proj1 (proj2 (proj2 (proj2 Ok)))).
  intros a o Path. destruct (only_frame _ _ _ Ok Path) as [-> ->]. destruct Ok as (Fix & M & Z & _).
  split; [lia|]. split; [right; lia|]. split; [exists (Some ("sender","c")); left; rewrite (proj2 (read_fixed s 12672 Fix ltac:(lia) ltac:(lia))); reflexivity|].
  split; [left; vm_compute; discriminate|contradiction].
Qed.
Section Any.
Variable hs : list havoc.
Local Abbreviation s0 := (pushed hs).
Local Abbreviation c0 := (targetcall hs xs m).
Lemma retained_start : retained shared input m s0 (kept F) (readonly F) (arrays F).
Proof.
  constructor.
  - split; [intros x _; reflexivity|]. split; [exact (fixed_push hs)|left; vm_compute; easy].
  - split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - intros g Bad. contradiction.
  - intros v Map Change. constructor; intros; contradiction.
  - intros n g flag. discriminate.
  - intros x P b obj Bad. contradiction.
  - apply PlainHandles.empty_shadows.
  - intros x X. exact ((fixed_push hs) x (metadata_range empty_frame _ X)).
Qed.
Lemma one_row : SelectCrossMap.rows shared md input s0 (top s0).
Proof.
  assert (Plan : exists pl rc, lower_function (module_symbols md) sender = Some pl /\
    allocated_context (module_symbols md) sender pl = Some rc /\
    frame_link rc input = 132376 /\ at_slot input (SelectRep.depth rc) = 132368).
  { eexists. eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. repeat split. }
  destruct Plan as (pl & rc & Lower & Ctx & Link & Floor).
  replace (top s0) with (frame_link rc input) by (rewrite Link; vm_compute; reflexivity).
  eapply SelectCrossMap.local; [now left|exact Lower|exact Ctx|rewrite Link; discriminate| | |lia|].
  - eapply loaded_origin; [exact first_ready|exact (linked_origins _ _ (runtime_ok empty_frame src ltac:(intros x Bad; contradiction)))|
      exact (metadata_intact _ _ _ _ _ _ _ retained_start)|now left|exact Lower|right; now left|].
    rewrite Link. vm_compute; reflexivity.
  - rewrite Floor. vm_compute; discriminate.
  - rewrite Link. replace (word_at s0 132376) with (top input) by (vm_compute; reflexivity). constructor.
Qed.
Lemma packet_at_start w K ro : SelectGenericSend.packet_at c0 (home_lower w K m ro s0) s0 0 args xs.
Proof.
  do 9 (split; [exists 0,0; split; [vm_compute; easy|split; [reflexivity|apply zero_lower]]|]). exact I.
Qed.
Lemma away x : private D' x -> ~ reserved s0 x.
Proof.
  unfold reserved. assert (R : limit s0 = 131072 /\ tls s0 = 128) by (vm_compute; easy).
  unfold cc,cc_at. rewrite (proj1 R),(proj2 R),sp_push. change (132064 <= x < 132432 -> ~ (98304 <= x < 132064 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia.
Qed.
Lemma reg : registered_generic shared input c0 F D'.
Proof.
  split.
  - split; [intros x X; split; [exact X|exact (away x X)]|]. split; [intros x cap Bad; contradiction|].
    split; [intros; discriminate|]. split; [intros x cap Bad; contradiction|].
    split; [apply PlainHandles.plain_separated; intros x X b r Bad; contradiction|split; intros b Bad; contradiction].
  - split; [intro x; split; [intro X; right; split; [exact X|exact (away x X)]|intros [Bad|[X _]]; [contradiction|exact X]]|].
    split; [intros x cap; change (False <-> False \/ False); tauto|].
    split; [intro b; change (False <-> False \/ False); tauto|].
    split.
    + intro i. split; [intro Bad; contradiction|intros [_ [Bad _]]; contradiction].
    + intros kind i. split; [intro Bad|intros [_ Bad]]; contradiction.
Qed.
Lemma valid : valid_context shared F c0.
Proof.
  split; [exact (caller hs empty_frame _ (ok_push hs))|].
  split; [intros x cap Bad; contradiction|]. split; [intros x X; exact X|].
  exact (scan empty_frame input s0 (kept F) m (ok_push hs) eq_refl ltac:(vm_compute; reflexivity)).
Qed.
Lemma prov : generic_provenance shared md first F c0 args.
Proof.
  split; [exact (proj1 (build src))|]. split; [exact first_ready|]. split; [reflexivity|]. split; [reflexivity|].
  split; [vm_compute; easy|]. split.
  - intros a o Path. exfalso. induction Path; [contradiction H; reflexivity|assumption].
  - split; [exact one_row|]. split; [intros x X; reflexivity|]. exact (packet_at_start shared _ (readonly F)).
Qed.
Lemma entered : SelectIndirectLink.entered_generic F shared c0 args.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; reflexivity|].
  split; [intros; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; easy|]. split; [exact retained_start|]. split; [reflexivity|].
  split; [vm_compute; easy|]. split; [intros x cap Bad; contradiction|]. split; [apply PlainHandles.plain_separated; intros x X b r Bad; contradiction|].
  split; [exact (initial_bytes _ _ _ first_ready)|]. destruct (initial_regions _ _ _ first_ready) as [Fit Empty].
  split; [exact Fit|]. split; [exact Empty|]. split; [apply sample_inline; reflexivity|].
  split; [vm_compute; lia|]. split; [vm_compute; reflexivity|exact (packet_at_start shared (kept F) (readonly F))].
Qed.
Lemma ask : SelectLibrary.generic_ask shared (program A) (addr A) (table A) first site binding xs m p (before hs) F input D'.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [exists sender; eexists; split; [now left|split; [left; reflexivity|now left]]|].
  split; [vm_compute; reflexivity|]. split; [split; [intros x X; reflexivity|split; [exact (fixed_before hs)|left; vm_compute; easy]]|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [vm_compute; easy|]. split; [reflexivity|]. split; [vm_compute; lia|].
  exact (conj valid (conj prov (conj entered reg))).
Qed.
End Any.
