(** The sender calls the adapter with nine pointers and a byte count.
    The adapter can read the packet without borrowing the stack words above
    its return address. *)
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
From Backend Require Import PacketEntry.
Lemma reg : registered_generic shared input child F D'.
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
Lemma valid : valid_context shared F child.
Proof.
  split; [apply (callers empty_frame input start frame_start); left; vm_compute; easy|].
  split; [intros x cap Bad; contradiction|]. split; [intros x X; exact X|].
  exact (scan empty_frame input start (kept F) m frame_start eq_refl eq_refl).
Qed.
Lemma prov : generic_provenance shared md first F child args.
Proof.
  split; [exact (proj1 (build src))|]. split; [exact first_ready|]. split; [reflexivity|]. split; [reflexivity|].
  split; [vm_compute; easy|]. split.
  - intros a o Path. exfalso. induction Path; [contradiction H; reflexivity|assumption].
  - split; [exact one_row|]. split; [intros x X; reflexivity|]. exact (packet_at_start shared _ (readonly F)).
Qed.
Lemma entered : SelectIndirectLink.entered_generic F shared child args.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; easy|]. split; [vm_compute; reflexivity|].
  split; [intros; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; easy|]. split; [exact retained_start|]. split; [reflexivity|].
  split; [vm_compute; easy|]. split; [intros x cap Bad; contradiction|]. split; [apply PlainHandles.plain_separated; intros x X b r Bad; contradiction|].
  split; [exact (initial_bytes _ _ _ first_ready)|]. destruct (initial_regions _ _ _ first_ready) as [Fit Empty].
  split; [exact Fit|]. split; [exact Empty|]. split; [apply sample_inline; reflexivity|].
  split; [vm_compute; lia|]. split; [vm_compute; reflexivity|exact (packet_at_start shared (kept F) (readonly F))].
Qed.
Lemma ask : SelectLibrary.generic_ask shared (program A) (addr A) (table A) first site binding xs m p u F input D'.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [exists sender; eexists; split; [now left|split; [left; reflexivity|now left]]|].
  split; [vm_compute; reflexivity|]. split; [split; [intros x X; reflexivity|split; [exact fixed_u|left; vm_compute; easy]]|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [vm_compute; easy|]. split; [reflexivity|]. split; [vm_compute; lia|].
  exact (conj valid (conj prov (conj entered reg))).
Qed.
Theorem packet_entry : SelectLibrary.generic_ask shared (program A) (addr A) (table A)
    first site binding xs m p u F input D' /\ getter_route pair locate src dst r (site_name site) /\
  defines_packet B site /\ locate (SelectLibrary.target u) = Some (dst,q) /\ unique_line pair locate src (S p) /\
  PacketRoot.Generic.ready W (program B) child /\ entry pair locate relocate W dst child /\
  get_reg S64 RDX (call_machine child) = 72 /\
  (forall x, stack (call_machine child)+8 <= x < stack (call_machine child)+40 -> ~ PacketRoot.lent child x).
Proof.
  split; [exact ask|]. split; [split; [discriminate|split; [reflexivity|eexists; split; reflexivity]]|].
  split.
  { exists leaf. split; [now left|]. do 5 (split; [reflexivity|]). split.
    - split; [vm_compute; lia|]. split; [reflexivity|]. do 9 (constructor; [right; right; now left|]). constructor.
    - eexists. eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|vm_compute; easy]. }
  split; [vm_compute; reflexivity|]. split; [exact unique|].
  split; [exact generic_start|]. split.
  - split; [exact (runtime_ok D' dst high_D)|]. split; [right; exact generic_start|]. split; [vm_compute; reflexivity|].
    apply (sites D'); vm_compute; easy.
  - split; [vm_compute; reflexivity|]. intros x X. apply away. change (132064 <= x < 132096) in X. change (132064 <= x < 132432). lia.
Qed.
