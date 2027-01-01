(** This two-cell allocator satisfies the full runtime contract and
    grants the first cell again after the caller frees it. The allocator
    requires an empty frame chain and two zero packet lowers. It has no
    global caches, so [spares] holds because the collector traces nothing
    and the packet carries no [[lower]]. The caller can still lend stack
    and thread storage.

    We check what happens when the caller frees the first object.
    We supply the resulting header directly instead of running a compiled
    wrapper for [free]. A separate example in the scratch file Promo.v
    checks how the runtime copies unnamed arguments. Its [common_grant]
    proof starts promotion and allocation from the same state. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Step
  Amd64Checks Amd64Aux Amd64NativeHeap Amd64Published Amd64Procedure SelectTerms
  Layout Amd64Poll Amd64AuditTransfer SelectFootprint SelectRep SelectRuntime PlainHandles.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition history v m := (forall x, 32 <= x < 112 -> mapped v x = true) /\
  forall i r, object_region i (m_regions m) = Some r ->
    (slot_base (addr i) /\ r_kind r = Heap) \/ (16 <= addr i < 32 /\ r_end r <= 32 /\ r_kind r = Stack).
Definition model := World arena_valid (fun c _ _ => above_arena (call_machine c)) history
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) arena_origins 2064
  (fun _ => None) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (16,32).

(** We put local variables below both heap cells. Creating a local or
    freeing it therefore leaves both cells available to the allocator. *)
Lemma reusing_stable : stable model.
Proof.
  intros v m t [Map Rows] Change. split; [exact Map|].
  change (SelectLocalSpace.local_change (16,32) m t) in Change.
  destruct Change as [b n Lo Hi Pos End Fresh|b e t Lo Hi At Same Outside|b e rs Lo Hi Pos End At Repl];
    cbn [fst snd] in *; intros i r F.
  - cbn [allocated m_regions object_region r_id] in F. destruct (oid_eqb (new_id m b) i) eqn:E.
    + apply oid_eqb_eq in E. subst i. injection F as <-. right. split; [now split|now split].
    + rewrite lookup_retire in F. destruct (object_region i _) as [s|] eqn:Old; [|discriminate].
      injection F as <-. exact (Rows _ _ Old).
  - rewrite Same in F. exact (Rows _ _ F).
  - cbn [m_regions] in F. rewrite (object_region_replace _ _ _ _ i Repl eq_refl) in F.
    destruct (oid_eqb i b) eqn:E; [|exact (Rows _ _ F)]. apply oid_eqb_eq in E. subst i.
    injection F as <-. right. split; [now split|split; [cbn; lia|reflexivity]].
Qed.

Definition clear_packet v := (word_at v (packet v (reg64_at v RDI) 0 true) =? 0) &&
  (word_at v (packet v (reg64_at v RDI) 8 true) =? 0).
Definition collect v := (top v =? 0) && clear_packet v && (reg64_at v RSI =? 16) &&
  (128 <=? reg64_at v RSP) && (128 <=? reg64_at v RDI).
Definition cell v := if cursor v =? 96 then 96 else 64.
Definition sweep v := set_bytes (fun x => if x <? 112 then arena_byte x else bytes v x) v.
Definition grant v := bump (sweep v) (cell v).
Definition request v := if collect v then Some (grant v) else None.
Definition runtime := mkLinkage (symbol_address arena_link) (fun name v =>
  if String.eqb name poll_helper then Some v else
  if String.eqb name "filc_allocate" then request v else
  if String.eqb name "filc_allocate_with_alignment" then
    if reg64_at v RDX =? 16 then request v else None
  else None) (helper_stop arena_link).

Lemma slots v : slot_base (cell v).
Proof. unfold cell,slot_base. destruct (_ =? _); auto. Qed.

Lemma unlinked v K m o i : top v = 0 -> ~ traced model K v o m i.
Proof.
  intro Zero. assert (No : forall p info, ~ linked_frame v o p info).
  { intros p info Chain. induction Chain; [contradiction|assumption]. }
  intro Trace. induction Trace as [b [p [info [Frame _]]]|b [p [info [Frame _]]]|n g f Cache|];
    [exact (No _ _ Frame)|exact (No _ _ Frame)|discriminate|assumption].
Qed.

Lemma uncarried v K m xs i : clear_packet v = true -> history v m ->
  List.length xs = 2%nat -> carried K v m xs i -> forall r, object_region i (m_regions m) <> Some r.
Proof.
  unfold clear_packet. rewrite andb_true_iff,!Z.eqb_eq. intros [A B] [_ Rows] Size H.
  induction H; [|intros r F; eapply IHcarried; eassumption]. intros r F.
  assert (Bound : (n < 2)%nat) by (rewrite <- Size; apply nth_error_Some; congruence).
  pose proof (Rows _ _ F) as [[[L|L] _]|[L _]].
  all: destruct n as [|[|n]]; try lia; change (8 * Z.of_nat 0) with 0 in *;
    change (8 * Z.of_nat 1) with 8 in *; lia.
Qed.

Lemma high v x : 112 <= x -> bytes (grant v) x = bytes v x.
Proof.
  intro X. cbn [grant bump sweep set_reg set_bytes bytes].
  rewrite (proj2 (Z.eqb_neq x 8) ltac:(lia)), (proj2 (Z.ltb_ge _ _) X). reflexivity.
Qed.

Lemma grant_call v : 128 <= reg64_at v RSP -> 128 <= reg64_at v RDI -> thread_call 0 None v (grant v).
Proof.
  intros Stack Thread. assert (Same : forall a, 128 <= a -> word_at (grant v) a = word_at v a).
  { intros a Hi. apply read_at_agree. intros i Range. apply high. lia. }
  split; [constructor|apply Same; unfold thread_top_frame; lia].
  - intros r Outside. destruct r; try reflexivity. exfalso. apply Outside. now left.
  - intros a [Lo _]. split; [apply Same; lia|reflexivity].
Qed.

Definition zero := mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None).
Lemma image v m : history v m -> arena_history (grant v) zero.
Proof.
  intros [Map _]. constructor; [|intros x _; split; [change (0 <= 0 < 256); lia|split; [reflexivity|now left]]|discriminate|reflexivity|reflexivity].
  - intros x X. split; [|apply Map; exact X]. cbn [grant bump sweep set_reg set_bytes bytes m_bytes zero].
    rewrite (proj2 (Z.eqb_neq x 8) ltac:(lia)),
      (proj2 (Z.ltb_lt _ _) (proj2 X)), Z.add_0_r. reflexivity.
Qed.

Definition q := mkReq 16 16 Heap.
Lemma reserve_ok K aligned v t : (aligned = true -> reg64_at v RDX = 16) ->
  request v = Some t -> allocation_effect model K history (fun c => above_arena (call_machine c)) aligned v t.
Proof.
  intros Align. unfold request,collect. destruct (_ && _) eqn:Test; [|discriminate].
  rewrite !andb_true_iff,!Z.eqb_eq,!Z.leb_le in Test.
  destruct Test as ((((Top & Packet) & Size) & Stack) & Thread). intros [= <-].
  split; [now apply grant_call|]. intros m ro arrays Hist (Auth & _ & Roots) Old.
  pose proof (slots v) as Slot.
  assert (Base : reg64_at (grant v) RAX + 16 = cell v).
  { unfold grant. destruct Slot as [E|E]; rewrite E; reflexivity. }
  rewrite Base,Size. assert (Req : heap_req (if aligned then reg64_at v RDX else 8) 16 = q).
  { destruct aligned; [rewrite Align by reflexivity|]; reflexivity. }
  rewrite Req.
  assert (Miss : forall i r, K i -> object_region i (m_regions m) = Some r -> False).
  { intros i r H F. exact (unlinked _ _ _ _ _ Top (Roots _ _ H F)). }
  split; [vm_compute; easy|]. split.
  { do 3 (split; [destruct Slot as [->| ->]; vm_compute; easy|]).
    intros i r F L C. destruct (proj2 Hist _ _ F) as [[_ Kind]|[Low [End _]]].
    - unfold victim. now rewrite Kind,L.
    - unfold collision,r_base in C. rewrite (proj1 (lookup_id _ _ _ F)),orb_true_iff,andb_true_iff,Z.eqb_eq,!Z.ltb_lt in C.
      destruct Slot; lia. }
  split; [destruct Slot as [->| ->]; vm_compute; easy|].
  split; [intros i r F _ H; exact (Miss i r H F)|]. split.
  { split; [exact (proj1 Hist)|]. intros i r. cbn [allocated m_regions object_region r_id].
    destruct (oid_eqb (new_id m (cell v)) i) eqn:E.
    - apply oid_eqb_eq in E. subst i. intros [= <-]. left. split; [exact Slot|reflexivity].
    - rewrite lookup_retire. destruct (object_region i (m_regions m)) as [s|] eqn:F; [|discriminate].
      intros [= <-]. destruct (proj2 Hist _ _ F) as [[S H]|[Low [End Kind]]].
      + left. split; [exact S|]. unfold retire. destruct (victim _ _ _); auto.
      + right. unfold retire,victim. rewrite Kind. auto. }
  set (b := cell v). set (j := new_id m b). set (next := allocated m q b).
  set (J := grow K j). set (A := fun x => if oid_eqb x j then 0 else arrays x).
  set (R := fun x => if oid_eqb x j then false else ro x).
  assert (Only : forall i r, J i -> object_region i (m_regions next) = Some r ->
    i = j /\ r = mkRegion j (b+16) Heap Live).
  { intros i r H. unfold next. cbn [allocated m_regions object_region r_id].
    destruct (oid_eqb (new_id m b) i) eqn:E.
    - apply oid_eqb_eq in E. subst i. intros [= <-]. split; reflexivity.
    - rewrite lookup_retire. destruct (object_region i (m_regions m)) as [s|] eqn:F; [|discriminate].
      destruct H as [H|H]; [contradiction (Miss i s H F)|]. subst i. unfold j in E. rewrite oid_eqb_refl in E. discriminate. }
  assert (Zero : forall i r, J i -> object_region i (m_regions next) = Some r -> A i = 0).
  { intros i r H F. rewrite (proj1 (Only i r H F)). unfold A. now rewrite oid_eqb_refl. }
  assert (ZA : A j = 0) by (unfold A; now rewrite oid_eqb_refl).
  assert (ZR : R j = false) by (unfold R; now rewrite oid_eqb_refl).
  assert (All : forall u, arena_history u zero -> heap_on J next R A u).
  { intros u U. destruct (arena_slot _ _ b U Slot) as [Head Arr]. constructor.
    2: { intros i r d s I D F G N. destruct (Only _ _ I F), (Only _ _ D G). congruence. }
    8: { intros i a box I (r & F & _ & NZ & _). contradiction (NZ (Zero _ _ I F)). }
    8: { intros k i Held. contradiction (Auth k i Held). }
    8: { intros k i h d Held. contradiction (Auth k i Held). }
    8: { intros x (k & i & Held & _). contradiction (Auth k i Held). }
    all: intros i r I F; destruct (Only _ _ I F) as [-> ->]; rewrite ?ZA,?ZR;
      change (addr j) with b; cbn [r_end].
    - destruct Head. constructor; auto; discriminate.
    - intros x X. destruct (arena_storage _ _ U x ltac:(destruct Slot; unfold b in *; lia)) as [B _].
      cbn [zero m_bytes] in B. cbn [next allocated m_bytes q req_extent].
      rewrite (proj2 (Z.leb_le _ _) (proj1 X)),(proj2 (Z.ltb_lt _ _) (proj2 X)).
      unfold arena_byte in B. destruct (Z.eqb_spec x 48),(Z.eqb_spec x 80); destruct Slot; unfold b in *; cbn; lia.
    - intros x X. apply (arena_storage _ _ U). destruct Slot; unfold b in *; lia.
    - exact Arr.
    - intros x [N _]. contradiction.
    - intros a [Lo [Hi _]]. change (b <= a) in Lo. change (a+8 <= b+16) in Hi.
      split; cbn [next allocated aux_at m_aux atomic_address q req_extent];
        rewrite (proj2 (Z.leb_le _ _) Lo),(proj2 (Z.ltb_lt a (b+16)) ltac:(lia)); reflexivity.
    - unfold b. destruct Slot as [->| ->]; reflexivity. }
  pose proof (image v m Hist) as Img. split; [now apply All|]. split; [exact Auth|].
  split; [intros k i Held; contradiction (Auth k i Held)|]. split.
  - intros c _ _. split; [|split; [|split]].
    4: { split; [exact Auth|]. intros x (k & i & Held & _). contradiction (Auth k i Held). }
    1: intros lw d flag.
    2,3: intros lw n.
    all: intros (i & r & a & D & F & _ & NZ & _); contradiction (NZ (Zero _ _ D F)).
  - split.
    + intros c [Low [Th Sp]] _ x Word i r I F. split.
      2: { split; [intros [NZ _]|intros a box (o & _ & _ & NZ & _)]; contradiction (NZ (Zero _ _ I F)). }
      destruct (Only _ _ I F) as [-> ->]. change (addr j) with b. cbn [r_end]. right. unfold b.
      destruct Word as [X|Meta|Frame|n g flag Bad|g Bad|u d s a lw Change D G P NZ];
        [unfold reserved,cc,cc_at in X; destruct Slot; lia|pose proof (arena_meta _ Meta); destruct Slot; lia|
         destruct Frame as (p & o & _ & High & [[Range|(i & [Lo _] & Range)]|(z & Aux & Range)]);
           try pose proof (storage_floor (call_machine c) (stack (call_machine c)+8) p o z (stack (call_machine c)+8) ltac:(lia) ltac:(lia) Aux); destruct Slot; lia|
         discriminate|contradiction|contradiction (NZ (Zero _ _ D G))].
    + split; [intros c _ _ x Bad; contradiction|]. intros c Above _ u _ Change.
      apply All. eapply arena_private; eassumption.
Qed.

(** The caller can lend the allocator memory above the two cells.
    We check that allocation leaves those bytes alone. *)
Theorem reusing_honest : honest model runtime.
Proof.
  constructor; try (unfold contract; intros; discriminate);
    try exact (linked_origins _ _ arena_honest); try exact (linked_singleton _ _ arena_honest).
  - intros v m [Map _]. exists 32. split; [reflexivity|]. split; [vm_compute; easy|].
    apply all_mapped_spec. intros i I. change (0 <= i < 4) in I. apply Map. lia.
  - intros K v t _ E. change (Some v = Some t) in E. injection E as E. subst t.
    split; [split; [constructor; unfold kept_regs; auto|reflexivity]|].
    intros m ro arrays Hist [Auth _] Heap. split; [exact Hist|]. split; [exact Heap|]. split; [exact Auth|]. split; auto.
  - intros K v t _ Call. apply reserve_ok; [discriminate|exact Call].
  - intros K v t _ Call. change ((if reg64_at v RDX =? 16 then request v else None) = Some t) in Call.
    destruct (Z.eqb_spec (reg64_at v RDX) 16); [now apply reserve_ok|discriminate].
  - intros name Report v t _ Call. unfold reporter in Report.
    repeat destruct Report as [E|Report]; try contradiction; subst name; discriminate.
  - intros name Partial v t _ Call. unfold partial in Partial.
    repeat destruct Partial as [E|Partial]; try contradiction; subst name; discriminate.
  - intros c name v t Input [Lim [Th Sp]] Call.
    assert (Pub : may_publish model name = false).
    { destruct (checked_valid _ _ _ Input) as [E|[E|[E|Report]]]; try (subst name; reflexivity).
      repeat destruct Report as [E|Report]; try contradiction; subst name; discriminate. }
    assert (Effect : t = v \/ (t = grant v /\ 128 <= stack v)).
    { cbn [runtime call_helper] in Call. unfold request in Call.
      repeat match type of Call with context [if ?test then _ else _] => destruct test eqn:? end;
        try discriminate; injection Call as Eq; try (left; congruence).
      all: right; split; [congruence|]; change (128 <= reg64_at v RSP);
        match goal with Test : collect _ = true |- _ => unfold collect in Test; rewrite !andb_true_iff,!Z.leb_le in Test; tauto end. }
    assert (Bytes : forall x, 112 <= x -> bytes t x = bytes v x).
    { intros x X. destruct Effect as [->|[-> _]]; [reflexivity|now apply high]. }
    assert (Map : mapped t = mapped v) by (destruct Effect as [->|[-> _]]; reflexivity).
    split; [now rewrite Map|]. split.
    + intros x Range _ _. apply Bytes. unfold lent,cc,cc_at in Range. lia.
    + split; [intros _ Apart; split; [|exact Apart]|].
      * split; [constructor|]. split; [intros x Bad; contradiction|]. split; [auto|constructor].
      * split; [reflexivity|]. split.
        { intros x Meta. pose proof (arena_meta _ Meta). rewrite Map,Bytes by lia. auto. }
        split.
        { assert (Same : forall a, stack v <= a -> same_word v t a).
          { intros a Lo. split; [|destruct Effect as [->|[-> _]]; reflexivity]. apply read_at_agree. intros i R.
            destruct Effect as [->|[_ High]]; [reflexivity|apply Bytes; lia]. }
          split.
          2: { intros p o Link Bound _ z Aux _. apply Same.
               exact (storage_floor v (stack v) p o z (stack v) ltac:(lia) ltac:(lia) Aux). }
          intros origin p o Link Bound. split; [apply Same; lia|]. split; [intro; apply Same; lia|].
          intros _ i [Lo _]. apply Same. lia. }
        split; [apply read_at_agree; intros i I; apply Bytes; lia|].
        unfold cache_effect. rewrite Pub. intros. discriminate.
  - intros c name v t _ _ _ _ x Bad. contradiction.
  - intros name v Input Ordinary Failed. destruct (checked_valid _ _ _ Input) as [E|[E|[E|Report]]]; try contradiction;
      subst name; [discriminate|exists Exhausted; reflexivity|exists Exhausted; reflexivity].
  - intros name v why Input Failed Stop. destruct (checked_valid _ _ _ Input) as [E|[E|[E|Report]]].
    + subst name. discriminate.
    + subst name. injection Stop as Eq. now left.
    + subst name. injection Stop as Eq. now left.
    + unfold reporter in Report. repeat destruct Report as [E|Report]; try contradiction; subst name; discriminate.
  - intros name v _. reflexivity.
  - unfold atomic_update. intros c v K m ro arrays b p Input. destruct (checked_valid _ _ _ Input) as [Bad|[Bad|[Bad|Report]]]; try discriminate.
    repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
  - unfold atomic_update. intros c v K m ro arrays b p Input. destruct (checked_valid _ _ _ Input) as [Bad|[Bad|[Bad|Report]]]; try discriminate.
    repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
  - intros name c v K m ro arrays [Bad|[Bad|[Bad|Report]]]; try discriminate.
    repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
Qed.

(** A successful allocation returns an actual heap witness for its new
    identity. The proof uses the allocation field of the complete record. *)
Definition step v m b := call_helper runtime "filc_allocate" v = Some (grant v) /\
  reg64_at (grant v) RAX + 16 = b /\ history v m /\ history (grant v) (allocated m q b) /\
  exists ro arrays, heap_on (plain (fun x => False \/ x = new_id m b)) (allocated m q b) ro arrays (grant v).

Lemma take v m b : history v m -> request v = Some (grant v) ->
  reg64_at v RSI = 16 -> reg64_at (grant v) RAX + 16 = b -> step v m b.
Proof.
  intros Hist Call Size Base. split; [exact Call|]. split; [exact Base|]. split; [exact Hist|].
  destruct (allocate_ok _ _ reusing_honest (SelectFootprint.plain (fun _ => False)) v (grant v) (or_intror (or_introl eq_refl)) Call) as [_ Run].
  specialize (Run m (fun _ => false) (fun _ => 0) Hist ltac:(apply plain_roots; intros; contradiction)
    ltac:(constructor; intros; contradiction)).
  rewrite Base,Size in Run. destruct Run as (_ & _ & _ & _ & Next & H & _).
  split; [exact Next|]. eexists. eexists. exact H.
Qed.

Definition start := set_bytes (fun x => if x =? 8 then 64 else arena_byte x) arena_start.
Definition first := grant start.
Definition old := Oid 64 O.
Definition one := allocated zero q 64.
Definition freed := mkMem (m_bytes one) [mkRegion old 64 Heap Freed] (m_aux one) (atomic_address one).
Definition marked := set_bytes (fun x => if x =? 48 then 64 else if x =? 62 then 4 else bytes first x) first.
Definition second := grant marked.
Definition two := allocated freed q 96.
Definition three := allocated two q 64.

(** The first and third pointers have the same address. After the
    caller frees the first object, only the third pointer can read the
    new object. We check the effect of freeing the first object on both
    the IR memory and the machine header. *)
Example third_grant : honest model runtime /\ step start zero 64 /\
  free_res (WPtr (mkPtr 64 (Obj old))) one = Some (ok,freed) /\
  header_at (set_reg S64 RCX 64 marked) 64 (mkRegion old 64 Heap Freed) false /\
  step marked freed 96 /\ step second two 64 /\ new_id two 64 = Oid 64 1%nat /\
  object_region old (m_regions three) = Some (mkRegion old 64 Heap Freed) /\
  access_res three 64 (Obj old) 8 Read 8 = Some (RTrap OutOfBounds) /\
  access_res three 64 (Obj (Oid 64 1%nat)) 8 Read 8 = Some ok.
Proof.
  split; [exact reusing_honest|]. split.
  { apply take; try reflexivity. split; [reflexivity|intros; discriminate]. }
  split; [reflexivity|]. split; [constructor; vm_compute; easy|].
  assert (H : step marked freed 96).
  { apply take; try reflexivity. split; [reflexivity|]. intros i r F.
    destruct (lookup_id _ _ _ F) as [Eq [<-|[]]]. subst i. left. split; [now left|reflexivity]. }
  split; [exact H|]. split; [apply take; [exact (proj1 (proj2 (proj2 (proj2 H))))|reflexivity|reflexivity|reflexivity]|].
  repeat split; reflexivity.
Qed.

Example blocked : request arena_start = None /\
  request (set_bytes (fun x => if x =? 520 then 64 else bytes second x) second) = None.
Proof. split; reflexivity. Qed.
