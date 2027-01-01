(** A library helper can return a private [[root]] after changing a cell
    and writing its result packet. The caller supplies only its own heap.
    The provider accounts for the private objects and the space between
    the two heaps before the helper runs. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks
  Amd64NativeHeap Amd64Published SelectTerms SelectFootprint SelectRep
  SelectRuntime SelectContext ProviderHistory.
From Backend Require SelectStoreHeap SelectRetained SelectFramed SelectInv
  SelectFramedSafety OpenIR DeliveryDesign.
Local Open Scope Z_scope.

(** The provider's extra objects must tolerate the same spills as the
    caller's objects. They cannot introduce a handle that only the
    library knows how to find. *)
Definition private_part s K P m ro arr u := forall t, mapped t = mapped u ->
  private_change s u t -> heap_on (Track P (handles K)) m ro arr t /\
  clear K P m arr t /\ clear P K m arr t.

(** A getter can leave the payload alone. A helper that records an
    error can first write an integer to a live writable object. The
    result packet and stack changes follow that optional store. *)
Definition helper s (J : tracked) ro m u n v := exists t,
  mapped t = mapped u /\ mapped v = mapped t /\ private_change s t v /\
  ((n = m /\ bytes t = bytes u) \/
   exists b r a z value, J b /\ ro b = false /\ object_region b (m_regions m) = Some r /\
     r_life r = Live /\ addr b <= a /\ a + Z.of_nat (size_bytes z) <= r_end r /\
     n = store_bytes m a (Z.of_nat (size_bytes z)) value /\
     forall x, bytes t x = write_at z (bytes u) a value x).

(** We compare all the shadow bytes with the original machine. This
    includes the boxes behind tagged entries. The helper need not
    preserve any particular values in the result packet. *)
Theorem transfer_joined w s J m ro arr u n v :
  private_heap s J m ro arr u ->
  protected_apart w s J m arr u -> shadow_rules w s J m arr u ->
  helper s J ro m u n v -> lock_state w (bytes v) (tls s) = lock_state w (bytes u) (tls s) ->
  m_regions n = m_regions m /\ private_heap s J n ro arr v /\
  protected_apart w s J n arr v /\ shadow_rules w s J n arr v.
Proof.
  intros Both Apart Rules (t & Map & Last & Packet & Write) Lock.
  pose proof (Both u eq_refl ltac:(intros; now split)) as Heap.
  assert (Store : m_regions n = m_regions m /\ m_aux n = m_aux m /\ private_heap s J n ro arr t /\
    forall b obj, J b -> object_region b (m_regions m) = Some obj ->
      forall x, shadow_bytes m arr u b obj x -> bytes t x = bytes u x).
  { destruct Write as [[-> Same]|(b & r & a & z & value & B & _ & F & _ & Lo & Hi & -> & W)];
      split; [reflexivity| |reflexivity|]; split; [reflexivity| |reflexivity|]; split.
    - intros y M C. apply Both; [congruence|]. intros x X. rewrite <- Same, <- Map. now apply C.
    - intros. now rewrite Same.
    - refine (SelectStoreHeap.private_payload_update _ _ _ _ _ u t b r a z value Both B F Lo Hi Map W _ _).
      + intros x R. specialize (Apart x (protect_reserved _ _ _ _ _ _ _ R) b r B F). lia.
      + intros y C d obj D G NZ p Pos lw x X.
        exact (proj1 (shadow_apart _ _ _ _ _ _ _ _ _ _ _ lw _ _ _ Apart Heap C D G Pos NZ eq_refl X B F)).
    - intros d obj D G x Inside. rewrite W. apply write_bytes_outside.
      destruct Inside as [A|(p & q & Box & Span)].
      + pose proof (space_on _ _ _ _ _ Heap d obj D G x A b r B F). lia.
      + pose proof (proj1 (boxes_on _ _ _ _ _ Heap d p q D Box) b r x B F Span). lia. }
  destruct Store as (Regions & Aux & Next & Same).
  assert (Keep : forall b obj, J b -> object_region b (m_regions m) = Some obj ->
    forall x, shadow_bytes m arr u b obj x -> bytes v x = bytes u x).
  { intros b obj B F x X. rewrite <- (Same b obj B F x X). apply Packet. intro Bad.
    assert (R : reserved s x) by (unfold reserved,cc,cc_at in *; lia).
    destruct (Apart x (protect_reserved _ _ _ _ _ _ _ R) b obj B F) as (_ & A & Q).
    destruct X as [I|(p & q & Box & Span)]; [contradiction|specialize (Q p q Box); lia]. }
  split; [exact Regions|]. split.
  - intros y M C. apply Next; [congruence|]. intros x X.
    destruct (C x X), (Packet x X). split; congruence.
  - split.
    + eapply protected_transport; [exact Apart|exact Heap|exact Regions|exact Lock|exact Keep].
    + eapply shadow_transport; [exact Rules|exact Heap|auto|auto|exact Regions|exact Aux|congruence|exact Lock|exact Keep].
Qed.

(** A provider with a separate record of its private objects can join
    them to the caller's heap before it handles the request. *)
Theorem transfer w s K P m ro arr u n v : let J := promote K P in
  private_heap s K m ro arr u -> private_part s K P m ro arr u ->
  protected_apart w s J m arr u -> shadow_rules w s J m arr u ->
  helper s J ro m u n v -> lock_state w (bytes v) (tls s) = lock_state w (bytes u) (tls s) ->
  m_regions n = m_regions m /\ private_heap s J n ro arr v /\
  protected_apart w s J n arr v /\ shadow_rules w s J n arr v.
Proof.
  intros J Caller Provider. apply transfer_joined.
  intros y M C. destruct (Provider y M C) as (D & L & R).
  exact (expose _ _ _ _ _ _ (Caller y M C) D L R).
Qed.

(** A buffered call pushes a return address. The provider can use its
    ordinary heap rule to expose the cell on the machine before that
    push. The helper then writes its reply into the thread's packet. *)
Theorem packet w c loan K m ro arr pushed J flag aux u n v : let s := call_machine c in
  retained w s m pushed K ro arr -> loan c ->
  keeps_heap w K loan pushed u m ro arr J m flag aux ->
  helper s J flag m u n v -> lock_state w (bytes v) (tls s) = lock_state w (bytes u) (tls s) ->
  m_regions n = m_regions m /\ private_heap s J n flag aux v /\
  protected_apart w s J n aux v /\ shadow_rules w s J n aux v.
Proof.
  intros s [_ _ _ Storage _ Apart Rules _] L (_ & _ & _ & Shadow & Protect & _ & Store).
  exact (transfer_joined w s J m flag aux u n v (Store c L Storage) (Protect c L Apart) (Shadow c L Rules)).
Qed.

(** A fast service supplies its IR effect and calling convention. The
    provider chooses flags and array addresses that describe both heaps,
    even for objects the caller forgot. The storage proof supplies the
    retained heap and both interpretations of the returned [[lower]]. *)
Theorem receive extra w ge site xs m F D inner k v n P ro arr p b r :
  let W := rebind w D in let s := outer F in let u := call_machine inner in
  let K := kept F in let J := promote K P in
  private_heap s K m ro arr u -> private_part s K P m ro arr u ->
  protected_apart W s J m arr u -> shadow_rules W s J m arr u ->
  helper s J ro m u n v -> lock_state w (bytes u) (tls s) = released ->
  lock_state w (bytes v) (tls s) = released -> represents_memory w v n ->
  cache_state w J n ro v -> metadata_kept w s v ->
  P b -> object_region b (m_regions m) = Some r -> r_life r = Live ->
  ptr_cap p = object_cap b (ro b) -> fn_ret (call_function inner) = RClass Syntax.P ->
  get_reg S64 RAX v = 0 -> get_reg S64 RDX v = ptr_addr p -> get_reg S64 RCX v = addr b ->
  k = continuation F -> SelectFramed.restored inner k v -> SelectInv.callers_linked W s u v ->
  (forall x, loan F x -> mapped v x = mapped s x) -> word_at v (tls s) = limit s ->
  SelectFramedSafety.returned_slots W F inner v J n -> SelectRetained.holds D W inner n v J ro arr ->
  OpenIR.E_roots extra ge site xs m (Ret (WPtr p)) n ->
  DeliveryDesign.receive (extra:=extra) w ge site xs m F D inner k v.
Proof.
  intros W s u K J Caller Provider Apart Rules Step Before After Hist Cache Meta
    B Fnd Live Cap Sig Ok Raw Lower Cont Rest Links Back Limit Slots Held Effect.
  destruct (transfer W s K P m ro arr u n v Caller Provider Apart Rules Step
    (eq_trans After (eq_sym Before))) as (Regions & Heap & Protected & Shadows).
  assert (Found : object_region b (m_regions n) = Some r) by now rewrite Regions.
  exists (Ret (WPtr p)),n. split; [|exact Effect]. exists J,ro,arr.
  split; [exact Cont|]. split; [exact Rest|]. split; [exact Links|]. split.
  - unfold SelectFramed.words_on,FileCall.returned_words. rewrite Sig. cbn [FileCall.registers FileCall.returned_pointer exit_registers].
    rewrite Lower,Cap. split; [split; [exact Ok|split; [exact Raw|]]|].
    all: left; left; split; [econstructor; exact Found|right; exists b; split; [reflexivity|now right]].
  - split.
    + constructor; [exact Hist| | |exact Heap|exact Cache|exact Protected|exact Shadows|exact Meta].
      * change (coherent v (lock_state w (bytes v) (tls s))). rewrite After.
        split; [constructor|]. split; [intros i I; contradiction|split; [auto|constructor]].
      * change (caches_apart s (lock_state w (bytes v) (tls s))). rewrite After. intros i I. contradiction.
    + exact (conj After (conj Back (conj Limit (conj Slots Held)))).
Qed.
