(** A loader supplies addresses, the provider attests handle identities,
    and the machine supplies bytes. We check these inputs without naming
    a particular capture. Stack availability remains a separate promise. *)
From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Values Memory Syntax Semantics.
From Backend Require Import Amd64Word Amd64Machine SelectRep SelectTerms SelectRuntime SelectFootprint SelectCrossEdge.
From Backend Require FixedActivation DirectInventory EntryOpaque ImageEnvironment.
From Backend Require Import HeapCheck Frozen Physical EntryPacket EntryFinite CallerChain CallerRoots
  EntryHeap EntrySpace EntryBridge.
Import ListNotations.
Local Open Scope Z_scope.

Definition ranges ks m v marker (os : list (Z*Z)) functions := let test := clear_range ks m v in
  test (marker-16) marker &&
  forallb (fun '(o,info) => test o (o+8) && test (info+16) (info+20) && test (info+36) (info+44)) os &&
  forallb (fun b => test (b-16) (b+24)) functions.

Lemma metadata_space ks m v w marker os functions : catalog w marker os functions ->
  (forall b, outside_function w b -> EntryOpaque.protected ks m v b) ->
  ranges ks m v marker os functions = true -> forall x, owns (keep ks) m (arr v) x -> ~ metadata w x.
Proof.
  intros [Base [Origins Functions]] Headers Ok x X.
  unfold ranges in Ok. apply andb_true_iff in Ok as [SO T]. apply andb_true_iff in SO as [S O].
  intros [Free|[(o & info & Row & R)|[(n & b & At & R)|(b & Pin & R)]]].
  - rewrite Base in Free. exact (outside _ _ _ _ _ S x X Free).
  - pose proof (proj1 (forallb_forall _ _) O _ (Origins _ _ Row)) as Both. cbn beta iota in Both.
    apply andb_true_iff in Both as [AB C]. apply andb_true_iff in AB as [A B].
    destruct R as [I|[I|I]];
      [exact (outside _ _ _ _ _ A x X I)|exact (outside _ _ _ _ _ B x X I)|exact (outside _ _ _ _ _ C x X I)].
  - apply (outside _ _ _ _ _ (proj1 (forallb_forall _ _) T _ (Functions _ _ At)) x X). unfold function_bytes in R. lia.
  - exact (proj2 (proj2 (proj2 (Headers b Pin) x R)) X).
Qed.

Definition test ks m v fs gs marker os functions :=
  heap_ok ks m v && stack_clear ks m v && frame_clear ks m v fs &&
  forallb (pair_ok ks m v) (pairs_of gs) && ranges ks m v marker os functions.

Theorem heap T w ks m v fs gs marker os functions :
  EntryOpaque.agrees T w -> EntryOpaque.check (ImageEnvironment.opaque_rows T) ks m v = true ->
  fresh m -> verified v fs -> test ks m v fs gs marker os functions = true ->
  catalog w marker os functions -> covers w gs v -> authorized w (keep ks) ->
  lock_state w (bytes v) (tls v) = released -> heap_facts w (keep ks) m v.
Proof.
  intros Agree Registry Fresh Chain Test Catalog Cover Issued Free.
  unfold test in Test. rewrite !andb_true_iff in Test. destruct Test as [[[[Ok Stack] Outer] Pairs] Meta].
  pose proof (proj1 (EntryOpaque.sound _ _ _ _ _ Agree Ok Registry)) as Headers.
  pose proof (reserve _ _ _ Stack) as Reserved.
  destruct (caches _ _ _ _ _ Cover Pairs) as [Caches Clear].
  assert (Safe : forall x, owns (keep ks) m (arr v) x ->
    ~ protected_word w v (plain (fun _ => False)) m (arr v) v x).
  { intros x X P. destruct P as [R|M|Frame|n g f At Span|g Pending Span|t b r a lw Change Bad].
    - exact (Reserved _ X R).
    - exact (metadata_space _ _ _ _ _ _ _ Catalog Headers Meta _ X M).
    - exact (frames _ _ _ _ Chain Outer _ X Frame).
    - exact (Clear _ _ _ At _ X Span).
    - rewrite Free in Pending. contradiction.
    - contradiction. }
  exact (conj (EntryOpaque.durable _ _ _ _ _ Agree Fresh Ok Stack Registry) (conj Caches
    (EntryOpaque.shadows _ _ _ _ _ Agree Fresh Ok Registry Safe Issued))).
Qed.

(** An entry packet carries argc, argv and envp. The fixed function
    receives only the narrowed count and argv. The caller must still
    retain both pointers while the adapter reads the packet. *)
Theorem enter T w A ks data hs storage v n a e fs gs marker os functions name f x y :
  let m := memory data hs storage in let c := mkFunctionCall name f (converted n a) m v in
  fn_params f = [(W,x);(P,y)] -> fn_ret f = RClass W -> fn_blocks f <> [] ->
  finite ks m v n a e fs gs -> test ks m v fs gs marker os functions = true ->
  EntryOpaque.agrees T w -> EntryOpaque.check (ImageEnvironment.opaque_rows T) ks m v = true ->
  EntryMetadata.check v marker os functions (pairs_of gs) = true ->
  backed v -> loader w v fs gs (get_reg S64 RSI v) -> catalog w marker os functions ->
  covers w gs v -> authorized w (keep ks) -> provider w v -> DirectInventory.pending w (program A) c ->
  local_requirements w (program A) c -> image w A c -> FixedActivation.admission w A c.
Proof.
  intros m c Params Ret Blocks (Packet & Layout & Fit & Cert) Test Agree Registry Metadata Pages Load Catalog Cover Issued Provider Cold Locals Image.
  assert (Headers : EntryMetadata.headers w v).
  { intros b Pin z R. apply andb_true_iff in Registry as [_ All].
    destruct (proj2 (EntryOpaque.registry _ _ _ _ _ Agree All b Pin) z R) as [Mapped [Away _]]. now split. }
  pose proof (EntryHeap.frozen data hs storage) as Fresh.
  pose proof (callers w ks m v fs gs _ Load Cert Issued (proj1 Fresh)) as Roots.
  exact (EntryCore.packet w A (fst ks) (keep ks) m (ro v) v n a e name f x y marker os functions (pairs_of gs)
    Params Ret Blocks (fun i I => I) Packet (canonical data hs storage) (regions _ Fit) Pages (space c (ro v) Layout Pages)
    Roots Catalog (fun key g flag At => proj1 (Cover key g flag At)) Metadata Headers Provider Cold Locals Image
    (heap T w ks m v fs gs marker os functions Agree Registry Fresh (proj1 Cert) Test Catalog Cover Issued (free _ _ _ Image))).
Qed.
