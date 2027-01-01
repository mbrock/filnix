(** The host passes a null pointer to the sender. We check the stack,
    the argument registers and the origin records without relying on
    either word that the [[thunk]] reads from the function object. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime PacketPlacement PacketSpace PacketLinks.
From Backend Require PlainHandles PacketRoot SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import ImageViews LocalImage LocalTable LocalBad SelectDriver.
Section Input. Variable data : Z -> Z.
Lemma preserve s v u t : limit s = 131072 -> tls s = 128 -> history_at data 54000 v t -> private_change s v u -> history_at data 54000 u t.
Proof.
  intros L T (M & Fix & Cases) Change.
  assert (Same : forall x, x < 128 \/ 2048 <= x < 54000 -> bytes u x = bytes v x /\ mapped u x = mapped v x).
  { intros x X. apply Change. unfold cc,cc_at,stack_slack. rewrite L,T. lia. }
  split; [intros x I; rewrite (proj2 (Same x ltac:(lia))); now apply M|]. split.
  - intros x I. destruct (Same x (or_intror I)) as [B N]. rewrite B,N. now apply Fix.
  - destruct Cases as [[E Z]|[E H]].
    + left. split; [exact E|]. rewrite (proj1 (Same 0 ltac:(lia))). exact Z.
    + right. split; [exact E|]. intros x I. rewrite (proj1 (Same x ltac:(lia))). now apply H.
Qed.
Lemma payload v u t K ro arr b r a z value : history_at data 54000 v t -> heap_on K t ro arr v -> K b ->
    object_region b (m_regions t) = Some r -> r_life r = Live -> Values.addr b <= a -> a + Z.of_nat (size_bytes z) <= r_end r ->
    mapped u = mapped v -> (forall x, bytes u x = write_at z (bytes v) a value x) ->
    history_at data 54000 u (store_bytes t a (Z.of_nat (size_bytes z)) value).
Proof.
  intros Hist H Keep F _ Lo Hi Map Write. destruct (stored_at _ _ _ _ _ _ _ Hist H Keep F) as [-> [-> _]].
  change (16 <= a) in Lo. change (a+Z.of_nat (size_bytes z) <= 96) in Hi.
  destruct Hist as (M & Fix & [[E _]|[E Head]]); [rewrite E in F; discriminate|].
  unfold write_at in Write. split; [unfold low; now rewrite Map|]. split.
  - intros x I. rewrite Write,Map,write_bytes_outside by lia. now apply Fix.
  - right. split; [exact E|]. intros x I. rewrite Write,write_bytes_outside by lia. now apply Head.
Qed.
Lemma zero_lower w K t ro v : home_lower w K t ro v 0 CNone.
Proof. left. left. split; [constructor|now left]. Qed.
Definition spec : interface.
Proof. let value := eval vm_compute in (function_interface (module_symbols together) sender) in
  lazymatch value with Some ?x => exact x end. Defined.
Lemma metadata_local x : metadata (at_file (view_at data) root) x -> 2048 <= x < 54000.
Proof.
  intros [Free|[(o & info & (key & [E|[E|[E|[E|[]]]]]) & Range)|[(n & b & Pin & Range)|(b & Bad & _)]]]; try contradiction.
  1: { change (2064-16 <= x < 2064) in Free. lia. }
  all: try (injection E as A B C; subst; lia).
  destruct (pin empty_frame _ _ Pin) as [_ ->]. unfold function_bytes in Range; lia.
Qed.
Lemma no_copy n : ~ copies_global together n.
Proof.
  intros (f & b & d & [E|[E|[]]] & Block & Inst); injection E as <-;
    destruct Block as [<-|[]]; destruct Inst as [Bad|[]]; discriminate.
Qed.
Hypothesis input_kind : data = contents \/ data = erased \/ data = tagged.
Lemma ceiling : limit (machine_at data) = 131072.
Proof. destruct input_kind as [->|[->| ->]]; reflexivity. Qed.
Local Ltac calc := destruct input_kind as [->|[->| ->]]; vm_compute; easy.
Definition other_spec := Eval vm_compute in function_interface (module_symbols together) leaf.
Lemma first_ready : ready (at_file (view_at data) root) together (call_at data).
Proof.
  assert (Hist : history_at data 54000 (machine_at data) m).
  { split; [intros x _; reflexivity|]. split; [intros x _; now split|left; destruct input_kind as [->|[->| ->]]; now split]. }
  constructor.
  - apply ready_admitted. split; [|split; [constructor; [reflexivity|constructor]|]].
    2: { intros g i [E|[E|[]]] Found; injection E as <-.
         - change (other_spec = Some i) in Found. unfold other_spec in Found. injection Found as <-. calc.
         - change (Some spec = Some i) in Found. injection Found as <-. calc. }
    split; [right; now left|]. exists spec,(Amd64AuditWorld.World (machine_at data) m (fun _ => false) (fun _ => CNone)).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i [Bad|[Bad|[]]]; discriminate|repeat split]]].
    split.
    + constructor; [calc|reflexivity|calc|calc|left; calc|intros r [<-|[]]; left; constructor].
    + split; [|split; [calc|split; [calc|split; [left; calc|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [apply PlainHandles.empty_callers; calc|].
      split; [unfold public_packet; cbn zeta; apply paired_one; split; [calc|exists 0; split; [calc|apply zero_lower]]|].
      split; [intros n g flag; discriminate|]. split; [|split; [apply PlainHandles.empty_shadows|split; [intros x Meta b r Bad; contradiction|apply empty_registration]]].
      split.
      { intros f [E|[E|[]]] which Kind; injection E as <-; destruct Kind as [<-|[<-|[]]];
          [exists 42624,41920|exists 43584,42880|exists 52352,51648|exists 53312,52608];
          split; [repeat first [left; reflexivity|right]| |repeat first [left; reflexivity|right]| |repeat first [left; reflexivity|right]| |repeat first [left; reflexivity|right]|];
          intros pl Lower; vm_compute in Lower; injection Lower as <-; destruct input_kind as [->|[->| ->]]; repeat split. }
      split.
      { intros o info (key & [E|[E|[E|[E|[]]]]]); injection E as X Y Z; subst o info; destruct input_kind as [->|[->| ->]]; (split; [discriminate|reflexivity]). }
      intros x Meta. split; [reflexivity|]. pose proof (metadata_local x Meta).
      destruct input_kind as [->|[->| ->]]; change (~ (98304 <= x < 132424+8 \/ 128 <= x < 128+24 \/ 256 <= x < 768)); lia.
  - exact Hist.
  - intros n b x Row Range. destruct (pin empty_frame _ _ Row) as [_ ->].
    unfold function_bytes in Range. destruct input_kind as [->|[->| ->]];
      change (~ (98304 <= x < 132424+8+8*0 \/ 128 <= x < 128+24 \/ 256 <= x < 768)); lia.
  - exact (initial_bytes _ _ _ arena_ready).
  - exact (initial_regions _ _ _ arena_ready).
  - reflexivity.
  - split; [intros n lk a items l flags [Bad|[Bad|[]]]; discriminate|intros; discriminate].
  - intros n [Bad _]. contradiction (no_copy n).
  - intros n g sig [[Bad _] _]. contradiction (no_copy n).
  - intros n [(f & b & d & xs & [E|[E|[]]] & Block & Inst) [Find _]]; injection E as <-;
      destruct Block as [<-|[]]; destruct Inst as [Eq|[]]; [discriminate|injection Eq as <- <- <-; discriminate].
  - intros n [Bad _]. contradiction (no_copy n).
  - intros v u t H C. split; [exact (preserve (machine_at data) v u t ceiling eq_refl H C)|reflexivity].
  - intros v u t K ro arr b r a z value H Heap Keep F Life Lo Hi Map Write.
    split; [exact (payload v u t K ro arr b r a z value H Heap Keep F Life Lo Hi Map Write)|reflexivity].
  - intros v u t K ro arr b r a p lw Hist0 H _ Keep F _ _ NZ. contradiction (NZ (proj2 (proj2 (stored_at _ _ _ _ _ _ _ Hist0 H Keep F)))).
  - apply flat_locals; [reflexivity|intros g [E|[E|[]]]; injection E as <-; reflexivity].
  - apply sample_inline; [reflexivity|exact ceiling|reflexivity].
  - apply empty_confined.
Qed.
End Input.
