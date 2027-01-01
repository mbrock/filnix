(** The wide-return control must keep the promoted [[snapshot]] alive
    even if the private body changes its stack. We check its header and
    payload against the public call's memory and exclude protected bytes. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Maps Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime Amd64Compiled Amd64AuditCompiler
  Located LocatedAllocation SelectDriver SelectStack SelectReturn SelectInv SelectLiveness PacketBodyCut
  SelectFootprint SelectRouting Amd64Published Amd64Step SelectFragment OpenLocated Amd64NativeHeap SelectRetained SelectHeap.
From Backend Require Import WideFixture SelectImportLane Amd64Xmm.
From Backend Require SelectHomes SelectVariadicStep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition m := ArenaEntry.m.
Definition t := SelectVariadicStep.promoted m xs 4096.
Definition ys := [WInt 4294967303; SelectVariadicStep.hidden m xs 4096].
(** The adapter enters the private body after it copies the packet.
    This machine supplies the base for the caller's [[frame]]. *)
Definition b := mach 24.
Definition inner := mkFunctionCall (impl_symbol 135 "take") (SelectHomes.private_body take) ys t b.
Definition pm := lo_place (layout_of md) take.
Lemma one_region i r : object_region i (m_regions t) = Some r -> i = Oid 4096 0 /\ r_end r = 4112 /\ r_life r = Live.
Proof. intros H. destruct (lookup_id _ _ _ H) as [<- [<-|[]]]. repeat split. Qed.
Definition span (p:Z) n := map (fun i => p+Z.of_nat i) (seq 0 n).
Lemma inside x p n : p <= x < p + Z.of_nat n -> In x (span p n).
Proof. intros H. apply in_map_iff. exists (Z.to_nat (x-p)). rewrite in_seq. lia. Qed.
Definition meta := flat_map (fun p => span p 40) [2048;15104;16016;16704;16976;17664].
Lemma metadata_in x : metadata Wd x -> In x meta.
Proof.
  unfold meta. rewrite in_flat_map. intros [Free|[(o & info & (key & [E|[E|[]]]) & Range)|[(n & base & Row & Span)|(? & BadOpaque & _)]]]; try contradiction.
  - exists 2048. split; [now left|]. change (2048 <= x < 2064) in Free. apply inside. lia.
  - injection E as _ <- <-. destruct (Z_lt_ge_dec x 16704); [exists 16016|exists 16704]; split; [simpl;tauto|apply inside;lia|simpl;tauto|apply inside;lia].
  - injection E as _ <- <-. destruct (Z_lt_ge_dec x 17664); [exists 16976|exists 17664]; split; [simpl;tauto|apply inside;lia|simpl;tauto|apply inside;lia].
  - injection Row as <-. exists 15104. split; [right;now left|]. apply inside. unfold function_bytes in Span. lia.
Qed.
Definition idx := Oid 4096 O.
Definition K := plain (fun i => i = idx).
Definition ro := fun _ : oid => true.
Definition zero := fun _ : oid => 0.
Definition u := mach 62.
Definition rc := context first.
Definition after g := set_bytes (write_at S64 (bytes u) (at_slot b 8) 4294967313) (extracted DoubleLane g u).
Section Save.
Variable flags0 : flag -> bool.
Let v := after flags0.

Lemma live_heap : private_heap s K t ro zero v.
Proof.
  intros q Map Change.
  assert (Bytes : forall x, 4080 <= x < 4112 -> bytes q x = bytes v x).
  { intros x X. apply Change. change (~ (98304 <= x < 132424 \/ 144 <= x < 152 \/ 256 <= x < 768)). lia. }
  constructor.
  - intros i r Hi F. change (i = idx) in Hi. subst i. change (Some (mkRegion idx 4112 Heap Live) = Some r) in F. injection F as <-.
    refine (header_unchanged v q 4096 _ _ Map (fun x X => Bytes x ltac:(lia)) _).
    clear. constructor. all: vm_compute. all: easy.
  - intros i r j r' -> -> _ _ Bad. contradiction.
  - intros i r Hi F x X. change (i = idx) in Hi. subst i. destruct (one_region _ _ F) as [_ [End _]]. rewrite End in X. change (4096 <= x < 4112) in X.
    rewrite Bytes by lia. assert (Test : forallb (fun k => (bytes v k =? m_bytes t k) && (0 <=? m_bytes t k) && (m_bytes t k <? 256)) (span 4096 16) = true) by (vm_compute;reflexivity).
    rewrite forallb_forall in Test. specialize (Test x ltac:(apply inside;lia)). rewrite !andb_true_iff,Z.eqb_eq,Z.leb_le,Z.ltb_lt in Test. tauto.
  - intros i r _ _ x _. rewrite Map. vm_compute;reflexivity.
  - intros i r Hi _. change (i = idx) in Hi. subst i. split.
    + unfold accessible. rewrite Map. vm_compute;reflexivity.
    + unfold Amd64Aux.aux_address. erewrite read_at_agree with (b':=bytes v); [vm_compute;reflexivity|]. intros i I. apply Bytes. change (0 <= i < 8) in I. change (4080 <= 4088+i < 4112). lia.
  - intros i r _ _ x [Bad _]. contradiction.
  - intros i r Hi F a [A [B C]]. change (i = idx) in Hi. subst i. destruct (one_region _ _ F) as [_ [End _]]. rewrite End in B. change (4096 <= a) in A.
    pose proof (Z.div_mod a 8 ltac:(lia)). assert (H0 : a = 4096 \/ a = 4104) by lia. destruct H0 as [-> | ->];split;vm_compute;reflexivity.
  - intros i r _ F _. now rewrite (proj1 (proj2 (one_region _ _ F))).
  - intros i a p _ (r & _ & _ & Bad & _). contradiction.
  - intros k i Bad. contradiction.
  - intros k i h j Bad. contradiction.
  - intros x (k & i & Bad & _). contradiction.
Qed.

Lemma protected : protected_apart Wd s K t zero v.
Proof.
  intros x H i r Hi F. change (i = idx) in Hi. subst i. split; [|split; [intros [Bad _]|intros a q (o & _ & _ & Bad & _)];contradiction].
  rewrite (proj1 (proj2 (one_region _ _ F))). change (x < 4080 \/ 4112 <= x).
  destruct H as [Res|Meta|[p [o [Link _]]]|n g flag Bad|g Bad|u j obj a lw _ _ _ _ Bad];try contradiction;try discriminate.
  - change (98304 <= x < 132432 \/ 128 <= x < 152 \/ 256 <= x < 768) in Res. lia.
  - apply metadata_in in Meta. unfold meta in Meta. apply in_flat_map in Meta as (p & P & X). apply in_map_iff in X as (k & <- & I).
    rewrite in_seq in I. destruct P as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]];lia.
  - exfalso. change (frame_chain s 0 0 p o) in Link. induction Link; [contradiction|assumption].
Qed.
End Save.
