(** The loader names the main function and the warm globals. An
    anonymous caller still has to supply its own descriptor. The
    machine bytes determine which of its slots the collector scans. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Published
  SelectStack SelectRep SelectRuntime.
From Backend Require Import HeapCheck Frozen StartWalk CallerChain.
From Backend Require Import SelectFootprint.
Import ListNotations.
Open Scope Z_scope.

Definition warm (gs : list global) := flat_map (fun '(_,_,g,b,ws) => match ws with
  | [p;q] => if (p =? b) && (q =? b) then [(g,b)] else [] | _ => [] end) gs.
Definition loader w v fs gs main :=
  (forall p, In p (positions fs) -> listed w (origin v p) (word_at v (origin v p))) /\
  (forall g b, In (g,b) (warm gs) -> exists n flag, data_cache w n = Some (Cache g b,flag)) /\
  exists n, function_lower w n = Some main.
Definition warm_at v (x : Z*Z) := let '(g,b) := x in
  accessible S64 g v && accessible S64 (g+8) v && (word_at v g =? b) && (word_at v (g+8) =? b).
Definition known (ks : keys) m main b := (b =? 0) || (b =? main) ||
  (existsb (oid_eqb (id b)) (fst ks) && live m (id b)).
Definition certificate ks m v fs gs main := verified v fs /\ reached ks m (Frozen.roots fs gs) = true /\
  Frozen.roots fs gs = Frozen.roots fs [] ++ map snd (warm gs) /\
  forallb (warm_at v) (warm gs) = true /\ forallb (known ks m main) (Frozen.roots fs []) = true /\
  forallb (fun b => oid_eqb b (id (addr b))) (fst ks) = true.

Theorem callers w ks m v fs gs main : loader w v fs gs main -> certificate ks m v fs gs main ->
  authorized w (keep ks) -> (forall b obj, object_region b (m_regions m) = Some obj -> r_life obj = Live) ->
  caller_roots w (keep ks) v m.
Proof.
  intros (Listed & CacheAt & Name) (V & Paths & Seeds & Warm & Known & Generation) Auth Life.
  pose proof (exact_slots _ _ _ V Listed) as Slots. destruct V as (Prefix & Good & _).
  rewrite forallb_forall in Good,Warm,Known,Generation.
  assert (Start : forall b, keep ks b -> In (addr b) (Frozen.roots fs gs) -> traced w (keep ks) v (saved_origin v) m b).
  { intros b B I. rewrite Seeds,in_app_iff in I. destruct I as [Stack|Global].
    - apply SelectRuntime.direct. now apply Slots.
    - apply in_map_iff in Global as [[g d] [E InG]]. cbn in E. subst d.
      destruct (CacheAt _ _ InG) as (n & flag & C). specialize (Warm _ InG). cbn [warm_at] in Warm.
      rewrite !andb_true_iff,!Z.eqb_eq in Warm. specialize (Generation b B). apply oid_eqb_eq in Generation.
      assert (Published : published v (Cache g (addr b))) by (unfold published,cache_pair; cbn [address payload_base]; tauto).
      pose proof (registered w (keep ks) v (saved_origin v) m _ _ _ C Published) as T.
      change (traced w (keep ks) v (saved_origin v) m (id (addr b))) in T. now rewrite <- Generation in T. }
  destruct (all_paths ks m _ _ Start (through_shadow w (keep ks) v (saved_origin v) m) Paths) as [Trace Special].
  split; [now exists (positions fs)|]. split.
  - intros p o Path. apply (chain _ _ Prefix) in Path as [P ->]. specialize (Good p P).
    unfold good in Good. rewrite !andb_true_iff,negb_true_iff,Z.eqb_neq,!Z.leb_le,forallb_forall in Good.
    destruct Good as [[[[[[[[[[[A B] C] D] E] F] G] Len] Zero] Sp] Th] M].
    refine (conj A (conj B (conj C (conj D (conj (Listed p P) (conj Sp _)))))).
    split.
    + unfold frame_apart,frame_apart_at,cc_at,tls,ordinary. intuition lia.
    + refine (conj E (conj F (conj G _))). split; [unfold count in Len; lia|].
      intros i R. change (0 <= i < count v p) in R. specialize (M (Z.to_nat i) ltac:(apply in_seq; lia)).
      unfold slot_address in M. now rewrite Z2Nat.id in M by lia.
  - split.
    { split; [exact Auth|]. split; [|intros b obj B F; exact (Trace b B)].
      intros k i I. right. right. destruct (Special k i I) as (b & obj & a & T & B & F & P & C).
      exists b,obj,a. exact (conj T (conj B (conj F (conj (Life _ _ F) (conj P C))))). }
    split.
    + intros p o Path. apply (chain _ _ Prefix) in Path as [P ->]. specialize (Good p P).
      unfold good in Good. rewrite !andb_true_iff,Z.eqb_eq in Good.
      destruct Good as [[[[_ Zero] _] _] _].
      cbn zeta. unfold aux_index. split; [intros; exfalso; tauto|intros i Impossible; exfalso; lia].
    + intros b Slot NZ. apply Slots in Slot. specialize (Known _ Slot). unfold known in Known.
      rewrite !orb_true_iff,!Z.eqb_eq,andb_true_iff,existsb_exists in Known.
      destruct Known as [[Bad| ->]|[[d [D Eq]] L]]; [contradiction|right; now left|].
      apply oid_eqb_eq in Eq. subst d. unfold live in L. destruct (object_region _ _) eqn:At; [|discriminate].
      left. exists (id b),r. auto.
Qed.
