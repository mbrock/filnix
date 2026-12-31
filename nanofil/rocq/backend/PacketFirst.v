(** The host calls the sender with a null pointer. We check the initial
    memory and the links between the two files before the first instruction
    runs. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime PacketPlacement PacketSpace PacketLinks.
From Backend Require PacketRoot SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma preserve s v u t : limit s = 131072 -> tls s = 128 -> history v t -> private_change s v u -> history u t.
Proof.
  intros L T (M & Fix & Cases) Change.
  assert (Same : forall x, x < 128 \/ 2048 <= x < 45000 -> bytes u x = bytes v x /\ mapped u x = mapped v x).
  { intros x X. apply Change. unfold cc,cc_at,stack_slack. rewrite L,T. lia. }
  split; [intros x I; rewrite (proj2 (Same x ltac:(lia))); now apply M|]. split.
  - intros x I. destruct (Same x (or_intror I)) as [B N]. rewrite B,N. now apply Fix.
  - destruct Cases as [[E Z]|[E H]].
    + left. split; [exact E|]. rewrite (proj1 (Same 0 ltac:(lia))). exact Z.
    + right. split; [exact E|]. intros x I. rewrite (proj1 (Same x ltac:(lia))). now apply H.
Qed.
Lemma payload v u t K ro arr b r a z value : history v t -> heap_on K t ro arr v -> K b ->
    object_region b (m_regions t) = Some r -> r_life r = Live -> Values.addr b <= a -> a + Z.of_nat (size_bytes z) <= r_end r ->
    mapped u = mapped v -> (forall x, bytes u x = write_at z (bytes v) a value x) ->
    history u (store_bytes t a (Z.of_nat (size_bytes z)) value).
Proof.
  intros Hist H Keep F _ Lo Hi Map Write. destruct (stored _ _ _ _ _ _ _ Hist H Keep F) as [-> [-> _]].
  change (16 <= a) in Lo. change (a+Z.of_nat (size_bytes z) <= 96) in Hi.
  destruct Hist as (M & Fix & [[E _]|[E Head]]); [rewrite E in F; discriminate|].
  unfold write_at in Write. split; [unfold low; now rewrite Map|]. split.
  - intros x I. rewrite Write,Map,write_bytes_outside by lia. now apply Fix.
  - right. split; [exact E|]. intros x I. rewrite Write,write_bytes_outside by lia. now apply Head.
Qed.
Lemma zero_lower w K t ro v : home_lower w K t ro v 0 CNone.
Proof. left. left. split; [constructor|now left]. Qed.
Definition spec : interface.
Proof. let value := eval vm_compute in (function_interface (module_symbols md) sender) in
  lazymatch value with Some ?x => exact x end. Defined.
Lemma first_ready : ready shared md first.
Proof.
  constructor.
  - apply ready_admitted. split; [|split; [constructor; [reflexivity|constructor]|]].
    2: { intros g i [E|[]] Found. injection E as <-. change (Some spec = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|]. exists spec,(Amd64AuditWorld.World input m (fun _ => false) (fun _ => CNone)).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i [Bad|[Bad|[]]]; discriminate|repeat split]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r [<-|[]]; left; constructor].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [apply no_frames; [reflexivity|intros b r Bad; contradiction]|].
      split; [unfold public_packet; cbn zeta; apply paired_one; split; [reflexivity|exists 0; split; [reflexivity|apply zero_lower]]|].
      split; [intros n g flag; discriminate|]. split; [|split; [split; [intros lw b flag|intros lw n]; intros (d & r & a & Bad & _); contradiction|split; [intros x Meta b r Bad; contradiction|apply empty_registration]]].
      split; [exact (records empty_frame src input (proj1 (proj2 initial)))|].
      split; [exact (listed_ok empty_frame input (proj1 (proj2 initial)))|].
      intros x Meta. split; [reflexivity|]. change (~ (98304 <= x < 132424+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)).
      pose proof (metadata_range empty_frame x Meta); lia.
  - exact initial.
  - intros n b x Row Range. destruct (pin empty_frame _ _ Row) as [_ ->].
    change (~ (98304 <= x < 132424+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768)). unfold function_bytes in Range. lia.
  - exact (initial_bytes _ _ _ arena_ready).
  - exact (initial_regions _ _ _ arena_ready).
  - reflexivity.
  - split; [intros n lk a items l flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n [Bad _]. contradiction (nocopy src n).
  - intros n g sig [[Bad _] _]. contradiction (nocopy src n).
  - intros n Out. destruct (external src n Out) as [_ ->]. split; [reflexivity|now exists 41040].
  - intros n [Bad _]. contradiction (nocopy src n).
  - intros v u t H C. split; [exact (preserve input v u t eq_refl eq_refl H C)|reflexivity].
  - intros. split; [eapply payload; eassumption|reflexivity].
  - intros v u t K ro arr b r a p lw Hist H Keep F _ _ NZ. contradiction (NZ (proj2 (proj2 (stored _ _ _ _ _ _ _ Hist H Keep F)))).
  - apply flat_locals; [reflexivity|intros g [E|[]]; injection E as <-; reflexivity].
  - apply sample_inline; reflexivity.
  - apply empty_confined.
Qed.
Theorem pair_links : (forall i, built (pair i)) /\ placed pair locate units relocate /\
  image_linked pair locate units relocate /\ image_links pair locate units relocate (ImageViews.constant shared) lookup /\
  entry pair locate relocate shared src first /\ locate (SelectReturn.caller_pc (call_machine first)) = None.
Proof.
  split; [exact build|]. split; [exact layout|]. split; [exact linked|]. split; [exact PacketLinks.image|].
  split; [|reflexivity]. split; [apply (runtime_ok empty_frame src); intros x Bad; contradiction|].
  split; [left; exact first_ready|]. split; [reflexivity|]. apply (sites empty_frame). vm_compute; easy.
Qed.
