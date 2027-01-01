(** The caller needs a unique lookup for each warm cache and for main.
    We check those lookups by name, but bound the memory they can expose
    by checking all rows, including the private rows of other files. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Values Memory.
From Backend Require Import Amd64Machine SelectRep SelectRuntime SelectFootprint.
From Backend Require ImageEnvironment EntryOpaque.
From Backend Require Import HeapCheck Frozen CallerChain CallerRoots EntrySpace EntryCore.
Import ListNotations.
Local Open Scope Z_scope.

Definition agrees T i w :=
  data_cache w = ImageEnvironment.cache_at T i /\ function_lower w = ImageEnvironment.lower T /\
  origin_table w = ImageEnvironment.origins T i /\ singleton w = ImageEnvironment.singleton_base T /\
  EntryOpaque.agrees T w.

Lemma view T i w : agrees T i (ImageEnvironment.view_of T i w).
Proof. repeat (split; [reflexivity|]). apply EntryOpaque.canonical. Qed.

Lemma hit {A B} (f : A -> B) test xs y :
  option_map f (ImageEnvironment.alone (filter test xs)) = Some y -> exists x, In x xs /\ f x = y.
Proof.
  destruct (filter test xs) as [|x [|z zs]] eqn:H; try discriminate.
  intros Eq. exists x. split.
  - assert (I : In x (filter test xs)) by (rewrite H; now left).
    now apply filter_In in I as [I _].
  - now inversion Eq.
Qed.

Definition same (x y : Z*Z) := (fst x =? fst y) && (snd x =? snd y).
Lemma equal x y : same x y = true -> x = y.
Proof.
  destruct x,y. unfold same. cbn. rewrite andb_true_iff,!Z.eqb_eq. now intros [-> ->].
Qed.
Definition pair g := (address g,payload_base g).
Definition warm_name T i x n := match ImageEnvironment.cache_at T i n with
  | Some (g,_) => same (pair g) x | None => false end.
Definition main_name T b n := match ImageEnvironment.lower T n with Some x => x =? b | None => false end.
Definition descriptors T i := map (fun '(_,o,a) => (o,a)) (ImageEnvironment.origins T i).
Definition callers T i v fs := forallb (fun p =>
  existsb (same (origin v p,word_at v (origin v p))) (descriptors T i)) (positions fs).
Definition names T i gs main :=
  forallb (fun x => existsb (warm_name T i x) (map fst (ImageEnvironment.caches T i))) (warm gs) &&
  existsb (main_name T main) (map ImageEnvironment.key (ImageEnvironment.functions T)).
Definition bounds T i marker os bs := (ImageEnvironment.singleton_base T =? marker) &&
  forallb (fun x => existsb (same x) os) (descriptors T i) &&
  forallb (fun r => existsb (Z.eqb (ptr_addr (ImageEnvironment.pointer r))) bs) (ImageEnvironment.functions T).
Definition covers_one gs v g flag :=
  existsb (fun h => same (pair g) (pair h)) (pairs_of gs) &&
  ((word_at v (address g) =? 0) || (word_at v (address g+8) =? 0) ||
    Bool.eqb (ro v (global_id (payload_base g))) flag).
Definition covered T i gs v := forallb (fun p => covers_one gs v (fst (snd p)) (snd (snd p)))
  (ImageEnvironment.caches T i).
Lemma one gs v g flag : covers_one gs v g flag = true ->
  In g (pairs_of gs) /\ (word_at v (address g) <> 0 -> word_at v (address g+8) <> 0 ->
    ro v (global_id (payload_base g)) = flag).
Proof.
  unfold covers_one. rewrite andb_true_iff,!orb_true_iff,!Z.eqb_eq. intros [A B]. split.
  - apply existsb_exists in A as (x & J & X). apply equal in X. destruct g,x. now inversion X; subst.
  - intros NZ NZ'. destruct B as [[Z|Z]|R]; [contradiction|contradiction|now apply Bool.eqb_prop].
Qed.
Definition check T i v fs gs main marker os bs := callers T i v fs && names T i gs main &&
  bounds T i marker os bs && covered T i gs v.

Theorem sound T i w v fs gs main marker os bs : agrees T i w ->
  check T i v fs gs main marker os bs = true ->
  loader w v fs gs main /\ catalog w marker os bs /\ covers w gs v.
Proof.
  intros (CacheAt & Lower & Origins & Base & _).
  unfold check,callers,names,bounds,covered. rewrite !andb_true_iff.
  intros [[[C [W M]] [[S O] F]] G].
  rewrite forallb_forall in C,W,O,F,G. unfold loader,catalog,covers,listed.
  rewrite CacheAt,Lower,Origins,Base. split; [split; [|split]|split; [split; [|split]|]].
  - intros p P. specialize (C p P). apply existsb_exists in C as (x & I & Eq).
    apply equal in Eq. subst x. apply in_map_iff in I as [[[k o] a] [Eq I]].
    exists k. change ((o,a) = (origin v p,word_at v (origin v p))) in Eq.
    injection Eq as Eo Ea. now rewrite <- Ea,<- Eo.
  - intros g b I. specialize (W _ I). apply existsb_exists in W as (n & _ & H).
    unfold warm_name in H. destruct (ImageEnvironment.cache_at T i n) as [[[a d] flag]|] eqn:L; try discriminate.
    apply equal in H. inversion H. subst. now exists n,flag.
  - apply existsb_exists in M as (n & _ & H). exists n. unfold main_name in H.
    destruct (ImageEnvironment.lower T n) as [b|]; try discriminate. apply Z.eqb_eq in H. now subst.
  - now apply Z.eqb_eq.
  - intros o a [k I]. assert (D : In (o,a) (descriptors T i)) by (apply in_map_iff; now exists (k,o,a)).
    specialize (O _ D). apply existsb_exists in O as (x & I' & Eq). apply equal in Eq. now subst.
  - intros n b L. unfold ImageEnvironment.lower,ImageEnvironment.named in L. apply hit in L as (r & I & Eq).
    specialize (F _ I). apply existsb_exists in F as (x & J & X). apply Z.eqb_eq in X. now rewrite <- Eq,X.
  - intros n g flag L. unfold ImageEnvironment.cache_at in L. apply hit in L as (p & I & Eq).
    specialize (G _ I). rewrite Eq in G. exact (one gs v g flag G).
Qed.
