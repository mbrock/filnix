(** Each file uses the same helpers. We check their contracts both when
    the adapter can copy its arguments and when it must stop instead. *)
From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
  SelectGetterExample SelectImportedExample ImageViews ViewCold LockHeap LockPublish LockHelpers
  Amd64GetterCold Amd64AuditRegisters Amd64AuditTransfer.
From Backend Require Import JointFiles JointWorld JointBase JointHeap JointPublish.
From Backend Require JointLinks JointReturns JointCopy.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma copied (available : bool) i v t : call_helper (rt available i) promote_name v = Some t -> can_copy v = true /\ t = copy v.
Proof.
  change ((if available && can_copy v then Some (copy v) else None) = Some t -> can_copy v = true /\ t = copy v).
  destruct available; [|discriminate]. cbn [andb].
  destruct (can_copy v); [intros [= <-]; now split|discriminate].
Qed.
Lemma agree (available : bool) i n v t : permit n v -> call_helper (rt available i) n v = Some t ->
  permit n v /\ call_helper (ViewCold.rt ViewFiles.src) n v = Some t.
Proof.
  intros P E. split; [exact P|]. destruct P as [[-> _]|(-> & R & _)]; [exact E|].
  change ((if reg64_at v RDI =? 128 then Some (finish v) else None) = Some t) in E.
  rewrite R in E. unfold ViewCold.rt. cbn [call_helper]. now rewrite R.
Qed.
Lemma untouched available i n v t x : permission n v -> call_helper (rt available i) n v = Some t ->
  98304 <= x -> bytes t x = bytes v x /\ mapped t x = mapped v x.
Proof.
  intros [Valid| ->] C Low.
  - destruct (agree available i _ _ _ Valid C) as [P Call].
    destruct (footprint _ _ _ _ P Call) as (_ & [M E] & _). split; [apply E; lia|now rewrite M].
  - destruct (copied available i v t C) as [_ ->]. split; [apply JointCopy.outside; lia|reflexivity].
Qed.
Lemma storage D c name v t : high_frame D -> high (call_machine c) -> permit name v ->
  call_helper (ViewCold.rt ViewFiles.src) name v = Some t -> borrowed_storage (W D) c name v t.
Proof.
  intros DH H P Call. destruct (footprint _ _ _ _ P Call) as (S & Kept & Reg).
  pose proof (word _ _ Kept) as Same. destruct Kept as [Map E].
  pose proof (proj1 (proj2 H)) as Thread.
  split; [intros; now rewrite Map|]. split.
  - intros x Loan _ _. apply E. unfold high in H. unfold lent,cc,cc_at in Loan. cbn zeta in Loan. lia.
  - split.
    + intros _ _. change (coherent t (generation (bytes t) (tls (call_machine c))) /\ caches_apart (call_machine c) (generation (bytes t) (tls (call_machine c)))).
      rewrite Thread. destruct (helper _ _ _ _ P Call) as [(-> & A & ->)|(-> & ->)].
      * destruct P as [[_ [M N]]|[Bad _]]; [|discriminate]. destruct (allowed_facts _ A) as (_ & _ & X & Y & _).
        split; [apply acquired; repeat split; assumption|]. intros g [<-|[]] x Range. apply clear; [unfold high in H; unfold LockHeap.high; lia|]. change (16 <= x < 16+16) in Range. lia.
      * split; [apply clean|intros g Bad; contradiction].
    + split; [intro Bad; exfalso; apply Bad; destruct P as [[-> _]|[-> _]]; simpl; auto|].
      split; [intros x Meta; split; [apply E; pose proof (meta D x Meta); lia|now rewrite Map]|].
      split.
      * split.
        -- intros o p a _ Low. split; [apply Same; lia|]. split; [intro; apply Same; lia|]. intros _ k [A _]. apply Same. lia.
        -- intros p o _ Low _ q Aux _. apply Same. exact (storage_floor v (stack v) p o q 48 ltac:(lia) ltac:(lia) Aux).
      * split; [apply (proj1 (Same (tls (call_machine c)) ltac:(lia)))|].
        destruct (helper _ _ _ _ P Call) as [(-> & A & ->)|(-> & ->)]; [|now apply publication].
        unfold cache_effect. change (may_publish (W D) begin_name) with false. intros n g flag Entry x Range.
        split; [|reflexivity]. unfold start. cbn [set_reg set_bytes bytes]. destruct (Z.eqb_spec x 40) as [->|]; [|reflexivity].
        destruct (published_entry _ _ _ Entry) as (_ & -> & _). cbn [address] in Range. lia.
Qed.
Theorem runtime (available : bool) i D : high_frame D -> honest (W D) (rt available i).
Proof.
  intro DH. constructor; try solve [intros; discriminate | unfold contract; intros v t [[[Bad _]|[Bad _]]|Bad]; discriminate | unfold contract; intros K v t [[[Bad _]|[Bad _]]|Bad]; discriminate].
  - intros n g flag E. destruct (published_entry _ _ _ E) as (-> & -> & ->). vm_compute. easy.
  - intros n which o info E. change (In (Some (n,which),o,info) origins) in E.
    repeat destruct E as [E|E]; try contradiction; injection E as A B C F; subst; split; reflexivity.
  - reflexivity.
  - intros b Bad. contradiction.
  - exact (JointLinks.functions available D i).
  - exact (JointLinks.fast_links available D i).
  - exact (JointLinks.getters available D i).
  - intros v m Rep. exists 32. split; [reflexivity|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros k I. change (0 <= k < 4) in I. apply (low _ _ Rep). left. lia.
  - intros v t [Valid|Bad] C; [|discriminate]. destruct (agree available i _ _ _ Valid C) as [P Call]. destruct (helper _ _ _ _ P Call) as [(_ & A & ->)|[Bad _]]; [|discriminate].
    destruct (allowed_facts _ A) as (R & _ & _ & _ & _ & _ & T & O).
    split; [exact (convention_ok _ _ _ _ _ P Call R)|]. split.
    + destruct P as [[_ [M N]]|[Bad _]]; [now apply lock_return|discriminate].
    + split.
      * intros _. rewrite (proj1 (word _ _ (starts v) (top v+8) ltac:(lia))). destruct (reg64_at v RSI =? 0); auto.
      * intros K m ro arr Hist [Auth _] Heap. exact (unchanged_heap D v _ begin_name DH (or_introl eq_refl) K m ro arr Hist Auth Heap).
  - intros v t [Valid|Bad] C; [|discriminate]. destruct (agree available i _ _ _ Valid C) as [P Call]. destruct (helper _ _ _ _ P Call) as [[Bad _]|[_ ->]]; [discriminate|].
    pose proof P as OK. destruct OK as [[Bad _]|(_ & R & S & L & Pair)]; [discriminate|].
    split; [exact (convention_ok _ _ _ _ _ P Call R)|]. split; [now apply unlock_return|apply unchanged_heap; [exact DH|now right]].
  - intros v t _ C. destruct (copied available i v t C) as [A ->]. exact (JointReturns.returns D v DH A).
  - intros name Report v t [[[-> _]|[-> _]]| ->]; unfold reporter in Report; repeat destruct Report as [Bad|Report]; try discriminate; contradiction.
  - intros name _ v t [Valid| ->] C.
    + destruct (agree available i _ _ _ Valid C) as [P Call]. exact (proj2 (proj2 (footprint _ _ _ _ P Call))).
    + destruct (copied available i v t C) as [A ->]. apply JointReturns.regs_ok.
  - intros c name v t Input Hi C. apply checked_valid in Input as [Valid| ->].
    + destruct (agree available i _ _ _ Valid C) as [P Call]. exact (storage D c _ _ _ DH Hi P Call).
    + destruct (copied available i v t C) as [A ->]. exact (JointReturns.storage D c v Hi A).
  - intros c name v t Input _ C _ x Priv. exact (untouched available i name v t x (checked_valid _ _ _ Input) C (DH x Priv)).
  - intros name v Input _ Call. apply checked_valid in Input as [[[-> _]|(-> & R & _)]| ->]; try (exists Exhausted; reflexivity).
    change ((if reg64_at v RDI =? 128 then Some (finish v) else None) = None) in Call. rewrite R in Call. discriminate.
  - intros name v why Input _ Stop. apply checked_valid in Input as [[[-> _]|[-> _]]| ->]; try discriminate; injection Stop as <-; [now right|now left].
  - intros ? ? _. reflexivity.
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [[[Bad _]|[Bad _]]|Bad]; discriminate.
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [[[Bad _]|[Bad _]]|Bad]; discriminate.
  - intros name c v K m ro arrays [[[Bad _]|[Bad _]]|Bad]; discriminate.
Qed.
