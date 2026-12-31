(** The sender leaves its frame on the stack while the adapter runs. We
    check that the collector can still find the roots it needs at entry. *)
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
Lemma away x : private D' x -> ~ reserved start x.
Proof. change (132064 <= x < 132432 -> ~ (98304 <= x < 132064 \/ 128 <= x < 152 \/ 256 <= x < 768)). lia. Qed.
Lemma roots_start : caller_roots W (kept F) start m.
Proof.
  destruct (scan D' start start (kept F) m frame_start eq_refl eq_refl) as (Shape & Words & Aux & _).
  apply import_map. split; [exact (conj Shape Words)|]. split; [apply PlainHandles.plain_roots; intros b obj Bad; contradiction|exact Aux].
Qed.
Lemma generic_start : PacketRoot.Generic.ready W other child.
Proof.
  constructor.
  - split; [now left|]. split; [reflexivity|]. split; [reflexivity|]. split; [now left|].
    split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|].
    split; [intros f spec [Eq|[]] Spec; injection Eq as <-; vm_compute in Spec; injection Spec as <-; vm_compute; easy|].
    split; [vm_compute; reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; easy|].
    exists args. eexists. eexists. exists (kept F),(readonly F).
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    split; [vm_compute; easy|]. split; [vm_compute; easy|].
    split; [split; [vm_compute; easy|split; [left; vm_compute; easy|intros; reflexivity]]|].
    split; [intros t _ _; constructor; intros; contradiction|]. split; [intros; contradiction|].
    split; [exact roots_start|]. split.
    + apply cells_from_packet.
      * change (PacketRoot.prefix_ok leaf args). split; [vm_compute; lia|]. split; [reflexivity|]. do 9 (constructor; [right; right; now left|]). constructor.
      * vm_compute; reflexivity.
      * exact (packet_at_start W (kept F) (readonly F)).
    + split; [intros; discriminate|]. split.
      * split; [exact (records D' dst start fixed_start)|]. split; [exact (listed_ok D' start fixed_start)|].
        intros x Meta. split; [reflexivity|]. change (~ (98304 <= x < 132064 \/ 128 <= x < 152 \/ 256 <= x < 768)). pose proof (metadata_range D' x Meta); lia.
      * split; [apply PlainHandles.empty_shadows|].
        split; [intros x Meta b r Bad; contradiction|]. split; [intros x X; split; [exact (away x X)|intros; discriminate]|].
        split; [intros p cap Bad; contradiction|]. split; [apply PlainHandles.plain_separated; intros x X b obj Bad; contradiction|].
        split; [intros p cap Bad; contradiction|]. split; [intros i Bad; contradiction|].
        split; [intros kind i Bad; contradiction|split; intros b Bad; contradiction].
  - exact (SelectContext.history _ _ _ _ _ _ _ retained_start).
  - intros n b x Row Range. destruct (pin D' _ _ Row) as [_ ->].
    change (~ (98304 <= x < 132064 \/ 128 <= x < 152 \/ 256 <= x < 768)). unfold function_bytes in Range. lia.
  - exact (initial_bytes _ _ _ first_ready).
  - exact (initial_regions _ _ _ first_ready).
  - reflexivity.
  - split; [intros n lk a items l flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n [Bad _]. contradiction (nocopy dst n).
  - intros n g sig [[Bad _] _]. contradiction (nocopy dst n).
  - intros n Out. destruct (external dst n Out) as [Bad _]. discriminate.
  - intros n [Bad _]. contradiction (nocopy dst n).
  - intros v u t H C. split; [exact (preserve start v u t eq_refl eq_refl H C)|reflexivity].
  - intros. split; [eapply payload; eassumption|reflexivity].
  - intros v u t K ro arr b r a p lw Hist H _ Keep Found _ _ NZ. contradiction (NZ (proj2 (proj2 (stored _ _ _ _ _ _ _ Hist H Keep Found)))).
  - apply flat_locals; [reflexivity|intros g [E|[]]; injection E as <-; reflexivity].
  - apply sample_inline; reflexivity.
  - exists input. split; [vm_compute; easy|]. intros x X. split; [exact X|exact (away x X)].
Qed.
