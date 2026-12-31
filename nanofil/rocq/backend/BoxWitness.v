(** Two [[root|roots]] keep the destination and the pointer's target
    alive through two stores and two comparisons. The second store
    reuses the box that the first store allocated. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics IRNotation.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64Flow Amd64Step Amd64NativeHeap Amd64Aux Amd64Published Amd64AuditTransfer Amd64AuditRegisters
  SelectTerms SelectHeap SelectFootprint SelectRep SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Inductive stage := Bare | First | Second | Last.
Definition value h := match h with Bare => 0 | First => 16 | Second => 32 | Last => 48 end.
Definition tag h := match h with Bare => 0 | _ => 129 end.
Definition id := Oid 64 O.
Definition obj := mkRegion id 80 Heap Live.
Definition target := Oid 160 O.
Definition other := mkRegion target 160 Heap Live.
Definition array h := match h with Bare => 0 | _ => 96 end.
Definition lower h := match h with Bare => 0 | _ => 160 end.
Definition gone := Oid 37024 O.
Definition old_frame := mkRegion gone 37024 Stack Freed.
Definition initial := mkMem (fun _ => 0) [obj;other;old_frame] (fun _ => CNone) (fun _ => None).
Definition put m x := store_atomic m 64 (mkPtr x (Obj target)).
Definition memory h := match h with
  | Bare => initial | First => put initial 16 | Second => put (put initial 16) 32
  | Last => put (put (put initial 16) 32) 48 end.
Definition low h x := match x with
  | 48 => 80 | 56 => array h | 64 | 128 => value h | 96 => tag h | 136 => lower h | 144 => 160 | _ => 0 end.
Definition image h v := (forall x, 48 <= x < 160 -> bytes v x = low h x) /\
  mapped v = (fun _ => true).
Definition maps h (ro : oid -> bool) (arrays : oid -> Z) :=
  ro id = false /\ ro target = false /\ arrays id = array h /\ arrays target = 0.

Lemma lookup h b r : object_region b (m_regions (memory h)) = Some r ->
  ((b = id /\ r = obj) \/ (b = target /\ r = other)) \/ (b = gone /\ r = old_frame).
Proof.
  assert (E : m_regions (memory h) = [obj;other;old_frame]) by (destruct h; reflexivity). rewrite E. clear E.
  cbn [object_region]. destruct (oid_eqb (r_id obj) b) eqn:B.
  - apply oid_eqb_eq in B. change (id = b) in B. intuition congruence.
  - destruct (oid_eqb (r_id other) b) eqn:D.
    + apply oid_eqb_eq in D. change (target = b) in D. intuition congruence.
    + destruct (oid_eqb (r_id old_frame) b) eqn:E; [|discriminate]. apply oid_eqb_eq in E.
      change (gone = b) in E. intuition congruence.
Qed.
Lemma found h (K : SelectFootprint.tracked) b r : ~ K gone -> K b -> object_region b (m_regions (memory h)) = Some r ->
  (b = id /\ r = obj) \/ (b = target /\ r = other).
Proof. intros Ex Keep F. destruct (lookup _ _ _ F) as [H|[-> _]]; [exact H|contradiction]. Qed.
Lemma source h b r a : object_region b (m_regions (memory h)) = Some r -> pointer_position (addr b) r a -> b = id /\ r = obj.
Proof. intros F P. destruct (lookup _ _ _ F) as [[H|[-> ->]]|[-> ->]]; [exact H| |];
  unfold pointer_position in P; cbn [addr target gone other old_frame r_end] in P; lia. Qed.
Lemma pos a : pointer_position (addr id) obj a -> a = 64 \/ a = 72.
Proof. change (64 <= a /\ a+8 <= 80 /\ a mod 8 = 0 -> a = 64 \/ a = 72).
  pose proof (Z.div_mod a 8 ltac:(lia)). lia. Qed.
Lemma read h v : image h v -> forall z a, 48 <= a -> a + Z.of_nat (size_bytes z) <= 160 ->
  read_at z (bytes v) a = read_at z (low h) a.
Proof. intros [B _] z a L H. apply read_at_agree. intros i I. apply B. lia. Qed.
Lemma box h v arrays b a q : image h v -> arrays id = array h -> box_at (memory h) arrays v b a q -> b = id /\ a = 64 /\ q = 128.
Proof.
  intros Im A (r & F & P & NZ & Align & E). destruct (source _ _ _ _ F P) as [-> ->].
  rewrite A in E,NZ. split; [reflexivity|]. destruct h; [contradiction| | |];
    destruct (pos _ P) as [->| ->]; change (addr id) with 64 in E;
    rewrite (read _ _ Im) in E by (vm_compute; easy); pose proof (Z.div_mod q 16 ltac:(lia));
    (change (0 = q+1) in E || change (129 = q+1) in E); lia.
Qed.
Lemma payload_bytes h x : 64 <= x < 80 -> low h x = m_bytes (memory h) x /\ 0 <= m_bytes (memory h) x < 256.
Proof.
  intros R. do 16 (destruct (Z.eq_dec x ltac:(match goal with H : ?n <= x < _ |- _ => exact n end)) as [->|?];
    [destruct h; vm_compute; easy|let y := fresh in match goal with H : ?n <= x < _ |- _ =>
      let z := eval vm_compute in (n+1) in assert (y : z <= x < 80) by lia; clear H end]). lia.
Qed.
Lemma heap_image h v (K : SelectFootprint.tracked) ro arrays : image h v -> maps h ro arrays -> K target -> ~ K gone ->
  (forall k i, ~ handles K k i) -> heap_on K (memory h) ro arrays v.
Proof.
  intros Im (RO & T & A & Z) Keep Ex NoneIssued. destruct Im as [B M]. pose proof (read h v (conj B M)) as R.
  constructor.
  - intros b r U F; destruct (found _ _ _ _ Ex U F) as [[-> ->]|[-> ->]]; rewrite ?RO,?T;
      constructor; cbn [set_reg mapped bytes]; try unfold accessible; cbn [mapped set_reg]; try rewrite M; try rewrite R by (vm_compute; easy);
      try reflexivity; try discriminate; destruct h; vm_compute; easy.
  - intros b r d s U V F G Ne. destruct (found _ _ _ _ Ex U F) as [[-> ->]|[-> ->]], (found _ _ _ _ Ex V G) as [[-> ->]|[-> ->]];
      try contradiction; cbn [addr id target obj other r_end]; lia.
  - intros b r U F x X. destruct (found _ _ _ _ Ex U F) as [[-> ->]|[-> ->]]; [|change (160 <= x < 160) in X; lia].
    change (64 <= x < 80) in X. rewrite B by lia. now apply payload_bytes.
  - intros. now rewrite M.
  - intros b r U F; destruct (found _ _ _ _ Ex U F) as [[-> ->]|[-> ->]]; rewrite ?A,?Z;
      unfold aux_address,accessible; rewrite M,R by (vm_compute; easy); destruct h; split; reflexivity.
  - intros b r U F x [NZ X] d s V G. destruct (found _ _ _ _ Ex U F) as [[-> ->]|[-> ->]]; [|contradiction].
    rewrite A in X,NZ. destruct (found _ _ _ _ Ex V G) as [[-> ->]|[-> ->]]; unfold in_array; rewrite ?Z;
      cbn [id obj other target addr r_end] in *; destruct h; cbn [array] in *; intuition lia.
  - intros b r _ F a P. destruct (source _ _ _ _ F P) as [-> ->]. rewrite A. destruct h; [destruct (pos _ P) as [->| ->]; split; reflexivity| | |];
      destruct (pos _ P) as [->| ->]; unfold shadow_on; cbn [array]; cbn zeta;
      rewrite R by (vm_compute; easy); unfold accessible; rewrite M; unfold resolved; cbn zeta;
      repeat rewrite R by (vm_compute; easy); try rewrite M.
    all: split; [vm_compute; easy|]; split; [vm_compute; easy|]; split; [reflexivity|]; split;
      [unfold pair_entry,accessible; rewrite ?M; try rewrite R by (vm_compute; easy); vm_compute; repeat split; easy|];
      split; [reflexivity|]; left; left; try solve [split; [constructor|now left]].
    all: split; [|right; exists target; now rewrite T].
    all: match goal with |- native_root ?m _ _ _ => pose proof (RegionRoot m ro target other eq_refl) as Root; rewrite T in Root; exact Root end.
  - intros b r U F. destruct (found _ _ _ _ Ex U F) as [[-> ->]|[-> ->]]; reflexivity.
  - intros b a q _ Q. destruct (box h v _ _ _ _ (conj B M) A Q) as (-> & -> & ->). split.
    + intros d r x V G X. destruct (found _ _ _ _ Ex V G) as [[-> ->]|[-> ->]]; unfold in_array; rewrite ?A,?Z;
        cbn [id obj other target addr r_end] in *; destruct h; cbn [array] in *; lia.
    + intros d y r _ Q'. destruct (box h v _ _ _ _ (conj B M) A Q') as (-> & -> & ->). auto.
  - intros k i Held. contradiction (NoneIssued k i Held).
  - intros k i h' j Held. contradiction (NoneIssued k i Held).
  - intros x (k & i & Held & _). contradiction (NoneIssued k i Held).
Qed.
