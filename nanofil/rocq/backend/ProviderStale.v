(** The caller keeps an unrelated object while the provider changes a
    hidden cell. The old IR snapshot must fail on the new machine. *)
From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64NativeHeap Amd64Published SelectHeap SelectFootprint.
From Backend Require Import ProviderHistory.
From Backend Require PrivateHeap.
Import ListNotations.
Local Open Scope Z_scope.
Definition b := Oid 112 O.
Definition d := Oid 64 O.
Definition p := mkPtr 112 (Obj b).
Definition r := mkRegion b 128 Heap Live.
Definition s := mkRegion d 80 Heap Live.
Definition m := mkMem (fun _ => 0) [r;s] (fun _ => CNone) (fun _ => None).
Definition v := mkMachine (fun _ => 0) (fun _ => false)
  (fun x => if x =? 96 then 128 else if x =? 48 then 80 else 0) (fun _ => true).
Definition K := plain (fun i => i = d).
Definition P (i : oid) := i = b.
Definition ro (_ : oid) := false.
Definition arr (_ : oid) := 0.

Lemma single i : i = b \/ i = d -> heap_on (plain (fun j => j = i)) m ro arr v.
Proof.
  intros Choice. constructor.
  2: { intros j o k t -> -> _ _ Ne. congruence. }
  5: { intros j o _ _ x [NZ _]. contradiction NZ. reflexivity. }
  7: { intros j a q _ (o & _ & _ & NZ & _). contradiction NZ. reflexivity. }
  7,8: intros k j Bad; contradiction.
  7: intros x (k & j & Bad & _); contradiction.
  all: intros j o J F; change (j = i) in J; subst j; destruct Choice as [->| ->];
    first [change (Some r = Some o) in F | change (Some s = Some o) in F]; injection F as <-.
  all: try (constructor; vm_compute; easy); try reflexivity; try (intros; split; reflexivity).
  all: intros x X; cbn [r s b d addr r_end] in X;
    split; [change ((if x =? 96 then 128 else if x =? 48 then 80 else 0) = 0);
    destruct (Z.eqb_spec x 96), (Z.eqb_spec x 48); lia|change (0 <= 0 < 256); lia].
Qed.

Lemma apart i j : (i = b /\ j = d) \/ (i = d /\ j = b) ->
  clear (fun a => a = i) (fun a => a = j) m arr v.
Proof.
  intros Choice. split.
  - intros a o c t -> -> F G _. destruct Choice as [[-> ->]|[-> ->]];
      first [change (Some r = Some o) in F; change (Some s = Some t) in G |
             change (Some s = Some o) in F; change (Some r = Some t) in G];
      injection F as <-; injection G as <-; vm_compute; intuition discriminate.
  - split; [intros a o _ _ x [NZ _]|intros a x q _ (o & _ & _ & NZ & _)]; contradiction NZ; reflexivity.
Qed.

Definition t := set_bytes (write_at S32 (bytes v) 112 37) v.
Definition n := store_bytes m 112 4 37.
Example hidden_write : ~ drop K P b /\ drop K P d /\ heap_on (drop K P) n ro arr t /\
  heap_on (promote K P) n ro arr t /\ read_at S32 (bytes t) 112 = 37 /\
  ~ heap_on (promote K P) m ro arr t.
Proof.
  pose proof (cycle [p] p b r K P m ro arr v 112 S32 37) as H. cbn zeta in H.
  assert (Reg : PrivateHeap.registered [p] m).
  { intros q [<-|[]]. exists b,r. split; [reflexivity|left; easy]. }
  specialize (H Reg (or_introl eq_refl) eq_refl eq_refl eq_refl eq_refl eq_refl
    ltac:(unfold K,plain; cbn; discriminate) (single d (or_intror eq_refl)) (single b (or_introl eq_refl))
    (apart d b (or_intror (conj eq_refl eq_refl))) (apart b d (or_introl (conj eq_refl eq_refl)))).
  specialize (H ltac:(vm_compute; easy) ltac:(vm_compute; easy) ltac:(intros i o _ _ NZ; contradiction NZ; reflexivity)).
  destruct H as (_ & _ & Same & Gone & _ & _ & Hidden & _ & _ & _ & _ & New & _ & Read & _ & Stale).
  split; [exact Gone|]. split; [apply Same; reflexivity|]. split; [exact Hidden|].
  split; [exact New|]. split; [exact Read|apply Stale; vm_compute; discriminate].
Qed.

(** Suppose the IR records the write but the provider restores the old
    machine bytes. Registration, liveness and the caller's heap all still
    hold. Only the provider's storage check detects the lost write. *)
Example lost_write : PrivateHeap.registered [p] n /\ object_region b (m_regions n) = Some r /\
  r_life r = Live /\ heap_on K n ro arr v /\ read_at S32 (bytes v) 112 = 0 /\
  read_at S32 (m_bytes n) 112 = 37 /\ ~ heap_on (Track P (handles K)) n ro arr v /\
  ~ heap_on (promote K P) n ro arr v.
Proof.
  split; [intros q [<-|[]]; exists b,r; split; [reflexivity|left; easy]|].
  split; [reflexivity|]. split; [reflexivity|]. split.
  - destruct (single d (or_intror eq_refl)) as [Head Apart Data Map Array Space Shadow Ends Boxes Headers Unique Free].
    constructor; [exact Head|exact Apart| |exact Map|exact Array|exact Space| |exact Ends|exact Boxes|exact Headers|exact Unique|exact Free].
    + intros i o I F x X. change (i = d) in I. subst i.
      change (Some s = Some o) in F. injection F as <-. change (64 <= x < 80) in X.
      cbn [n store_bytes m_bytes]. rewrite (proj2 (Z.leb_gt 112 x) ltac:(lia)).
      exact (Data d s eq_refl eq_refl x X).
    + intros i o I F a A. exact (Shadow i o I F a A).
  - split; [reflexivity|]. split; [reflexivity|].
    assert (Bad : forall J : tracked, J b -> ~ heap_on J n ro arr v).
    { intros J B H. pose proof (proj1 (payload_on _ _ _ _ _ H b r B eq_refl 112 ltac:(vm_compute; easy))) as E.
      vm_compute in E. discriminate. }
    split; apply Bad; [reflexivity|right; reflexivity].
Qed.
