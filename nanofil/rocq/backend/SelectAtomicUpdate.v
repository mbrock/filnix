(** An atomic pointer store can allocate a box. A compare and swap can
    also recover the old pointer's [[capability]]. Both helpers leave the
    region table intact, so the caller keeps all its earlier roots. *)

From Stdlib Require Import List Bool String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Checks Amd64NativeHeap Amd64PointerCheck Amd64AuditRegisters Amd64AuditTransfer Located
  SelectTerms SelectRep SelectRuntime SelectFootprint SelectRetained SelectScalar SelectAtomicRead.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition update_name (cas : bool) := if cas then "filc_strong_cas_ptr_with_manual_tracking"
  else "filc_store_ptr_atomic_outline".

Lemma update_retained w md c l last v t K ro arrays (J : tracked) arr rt cas :
  let name := update_name cas in let m := lc_mem l in let next := lc_mem last in
  ready w md c -> honest w rt -> checked_input w name v -> borrows w c name v ->
  call_helper rt name v = Some t -> helper_prefix c v -> retained_on w md c l v K ro arrays ->
  borrowed_storage w c name v t -> m_regions next = m_regions m -> represents_memory w t next ->
  (forall b, K b -> J b) -> keeps_heap w K (loans w name v) v t m ro arrays J next ro arr ->
  (forall i r, object_region i (m_regions m) = Some r -> r_life r = Live -> J i -> K i) ->
  retained_on w md c last t J ro arr /\
  lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c)).
Proof.
  intros name m next Ready H Valid Loan Call Prefix [_ Lock Apart Private Data Meta Shadows Initial Held Hidden]
    (_ & _ & Locks & Same & Saved & _ & _ & Caches) Regions Hist Grow (_ & _ & NewHandles & Rules & Protect & Space & Stable) Back.
  destruct (Locks Lock Apart) as [Lock' Apart']. split.
  - constructor; try assumption.
    + now apply (Stable c Loan).
    + change (cache_state w J next ro t). unfold cache_state. rewrite Regions.
      pose proof (cache_unchanged _ _ _ _ v t Data ltac:(unfold name in Caches; destruct cas; exact Caches)) as Cache.
      intros n g flag F. destruct (Cache n g flag F) as (A & B & Published).
      split; [exact A|]. split; [exact B|]. intros X Y. destruct (Published X Y) as (Addr & Base & Root & Rest).
      exact (conj Addr (conj Base (conj (Grow _ Root) Rest))).
    + exact (Protect c Loan Meta).
    + exact (Rules c Loan Shadows).
    + eapply keep_metadata; eassumption.
    + eapply held_helper with (name:=name); [exact Ready|exact H|exact Valid|exact Loan|exact Call|exact Prefix|eassumption|exact Held|apply (Space c Loan)| |].
      * intros i I. destruct (Hidden _ I) as [e F]. exact (Back _ _ F eq_refl).
      * intros lw cap Meta' Lower. eapply home_change; [exact Lower|exact Regions|auto|intros; now apply NewHandles|auto|exact Meta'].
    + unfold next in Regions. rewrite Regions. exact Hidden.
  - apply Same. unfold name. destruct cas; intros [Bad|[Bad|[Bad|[]]]]; discriminate.
Qed.

(** A comparison tests the address, even when the old and expected
    pointers have different lower bounds. Only a successful comparison
    replaces the pair. An unconditional store always replaces it. *)
Definition updated (cas : bool) m x expected p :=
  if (if cas then atomic_addr m x =? expected else true) then store_atomic m x p else m.

Lemma update_pair w md c l last v rt cas K ro arrays cap x expected p :
  let m := lc_mem l in let outer := call_machine c in let name := update_name cas in
  let next := updated cas m x expected p in let args := if cas then 16 else 0 in
  ready w md c -> honest w rt -> retained_on w md c l v K ro arrays ->
  lower_on K m ro v (reg64_at v RDX) cap -> access_res m x cap 8 Write 8 = Some ok ->
  rooted w K v (word_at v (top v+8)) m -> helper_prefix c v -> limit outer <= stack v + args ->
  reg64_at v RDI = tls outer -> reg64_at v RSI = x ->
  (if cas then reg64_at v R8 = expected /\ reg64_at v RCX = 0 /\ accessible S64 (stack v) v = true /\
    accessible S64 (stack v+8) v = true else True) ->
  ptr_addr p = (if cas then word_at v (stack v) else reg64_at v RCX) ->
  home_lower w K m ro v (if cas then word_at v (stack v+8) else reg64_at v R8) (ptr_cap p) ->
  checked_input w name v -> borrows w c name v -> lc_mem last = next ->
  match call_helper rt name v with
  | None => helper_stop rt name v = Some Exhausted
  | Some t => thread_call args None v t /\
      (forall y, stack v + args <= y < stack outer + 8 -> ~ (tls outer <= y < tls outer+24) -> bytes t y = bytes v y) /\
      lock_state w (bytes t) (tls outer) = lock_state w (bytes v) (tls outer) /\
      exists (J : SelectFootprint.tracked) arr, (forall i, K i -> J i) /\
        (forall k i, handles K k i -> handles J k i) /\
        (forall i r, object_region i (m_regions m) = Some r -> r_life r = Live -> J i -> K i) /\
        retained_on w md c last t J ro arr /\
        (cas = true -> reg64_at t RAX = atomic_addr m x /\ home_lower w J next ro t (reg64_at t RDX) (aux_at m x))
  end.
Proof.
  intros m outer name next args Ready H State Root Pass Roots Prefix Low Thread Addr Setup Value Lower Valid Loan Last.
  pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Heap.
  destruct (retained_range _ _ _ _ _ _ _ _ 8 _ _ Heap Root ltac:(lia) Pass)
    as (b & obj & Base & B & Found & Lo & Hi & Cap).
  rewrite Base in Lo.
  destruct (pair_value _ m _ _ _ b obj x Heap B Found (conj Lo (conj Hi (access_aligned _ _ _ _ _ _ Pass)))
    (proj2 (retained_load _ _ _ _ _ _ _ _ 8 _ _ S64 Heap Root ltac:(cbn; lia) Pass))) as (Old & Prev & _).
  assert (U : atomic_update w rt cas) by (destruct cas; [apply atomic_cas_ok|apply atomic_store_ok]; exact H).
  specialize (U c v K m ro arrays b p Valid Loan Thread (protected_at _ _ _ _ _ _ _ _ State)
    (shadows_at _ _ _ _ _ _ _ _ State) (history_at _ _ _ _ _ _ _ _ State) Roots Heap B (eq_sym Base)).
  cbn zeta in U. rewrite Addr,<- Cap,Old in U. fold (update_name cas) in U. fold name in U.
  specialize (U Pass ltac:(destruct cas; [exact (proj2 Setup)|exact I]) Value Lower).
  assert (Put : (if cas then atomic_addr m x =? reg64_at v R8 else true) =
    (if cas then atomic_addr m x =? expected else true)) by (destruct cas; [now rewrite (proj1 Setup)|reflexivity]).
  rewrite Put in U. fold (updated cas m x expected p) in U. fold next in U.
  destruct (call_helper rt name v) as [t|] eqn:Call; [|exact U].
  destruct U as (Conv & Hist & Bytes & Result & array & NZ & Same & Stable).
  split; [exact Conv|]. split.
  { intros y Y. apply Bytes; [fold outer; unfold stack_slack; lia|exact Y]. }
  assert (Regions : m_regions (lc_mem last) = m_regions m) by
    (rewrite Last; unfold next,updated; destruct (if cas then atomic_addr m x =? expected else true); reflexivity).
  rewrite <- Last in Hist,Stable.
  assert (Back : forall i r, object_region i (m_regions m) = Some r -> r_life r = Live ->
    K i \/ (cas = true /\ snd (atomic_pair v x (arrays b) (addr b)) = addr i /\ aux_at m x = object_cap i (ro i)) -> K i).
  { intros i r F Live [I|(_ & _ & Eq)]; [exact I|].
    destruct Prev as [[[_ [Bad|(j & E & Keep)]]|(j & obj' & O & Dead & _ & E & _)]|[(? & Bad & _)|[(? & Bad & _)|(? & ? & Bad & _) ]]].
    + unfold object_cap in Eq. destruct (ro i); congruence.
    + unfold object_cap in Eq,E. destruct (ro i),(ro j); congruence.
    + assert (i = j) by (unfold object_cap in Eq,E; destruct (ro i),(ro j); congruence).
      subst j. rewrite F in O. injection O as <-. congruence.
    + unfold object_cap in Eq. destruct (ro i); congruence.
    + unfold object_cap in Eq. destruct (ro i); congruence.
    + unfold object_cap in Eq. destruct (ro i); congruence. }
  destruct (update_retained w md c l last v t K ro arrays (Track (fun i => K i \/ (cas = true /\ snd (atomic_pair v x (arrays b) (addr b)) = addr i /\ aux_at m x = object_cap i (ro i))) (handles K)) _ rt cas Ready H Valid Loan Call Prefix State
    (borrowed_ok _ _ H _ _ _ _ Valid Loan Call) Regions Hist (fun i I => or_introl I) Stable Back) as [After Locks].
  split; [exact Locks|]. eexists _,_. split; [|split; [|split; [|split; [exact After|]]]].
  - intros i I. now left.
  - intros k i Held. exact Held.
  - exact Back.
  - intro Compare. destruct (Result Compare) as (AX & DX & Home). rewrite DX. now split.
Qed.
