(** A fast library getter can return the same private [[root]] to many
    callers. Some callers still hold the pointer. Others have forgotten
    it, so their maps need not describe its header or shadow array. *)
From Stdlib Require Import List ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalCalls ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64Checks Amd64NativeHeap SelectTerms SelectHeap SelectFootprint SelectRep
  SelectRuntime SelectContext SelectImport SelectCrossEdge ImageViews ProviderHistory.
From Backend Require SelectFramed SelectFramedSafety SelectInv SelectRetained SelectFile
  DirectManifest NextChoice LibraryChoice LibraryMixed LibraryOffer LinkedRequests
  BufferedOrigin DeliveryDesign ProviderReply OpenIR LocatedMemory.
Import ListNotations.
Local Open Scope Z_scope.

(** The provider can fill gaps in the caller's maps. A shadow may still
    describe a freed object outside the caller's heap, so its read-only
    flag must also stay the same. *)
Lemma remap s K m ro arr u flags arrays :
  private_heap s K m ro arr u ->
  (forall i, K i -> flags i = ro i /\ arrays i = arr i) ->
  (forall i r, object_region i (m_regions m) = Some r -> r_life r = Freed -> flags i = ro i) ->
  private_heap s K m flags arrays u.
Proof.
  intros Old Agree Dead v M C. pose proof (Old v M C) as H.
  assert (Box : forall i a q, K i -> box_at m arrays v i a q -> box_at m arr v i a q).
  { intros i a q I. unfold box_at. now rewrite (proj2 (Agree i I)). }
  constructor.
  - intros i r I. rewrite (proj1 (Agree i I)). exact (headers_on _ _ _ _ _ H i r I).
  - exact (disjoint_on _ _ _ _ _ H).
  - exact (payload_on _ _ _ _ _ H).
  - exact (mapped_on _ _ _ _ _ H).
  - intros i r I. rewrite (proj2 (Agree i I)). exact (array_on _ _ _ _ _ H i r I).
  - intros i r I F x X d obj D. unfold in_array in *. rewrite (proj2 (Agree i I)) in X.
    rewrite (proj2 (Agree d D)). exact (space_on _ _ _ _ _ H i r I F x X d obj D).
  - intros i r I F a A. rewrite (proj2 (Agree i I)).
    pose proof (shadows_on _ _ _ _ _ H i r I F a A) as S.
    unfold shadow_on in *. destruct (arr i =? 0); [exact S|].
    destruct S as (L & U & Map & Pair & Even & Root). do 5 (split; [assumption|]).
    revert Root. generalize (aux_at m a), (SelectFootprint.resolved v (read_at S64 (bytes v) (arr i + (a-Values.addr i)))).
    intros cap lw [[[R Held]|(j & o & G & Life & Rest)]|Other]; [left; left|left; right|now right].
    + destruct R as [|j o G]; [split; [constructor|now left]|].
      assert (J : K j) by (destruct Held as [Bad|(d & E & D)]; unfold object_cap in *;
        [destruct (ro j); discriminate|destruct (ro j),(ro d); congruence]).
      rewrite <- (proj1 (Agree j J)). split; [econstructor; exact G|right; now exists j].
    + exists j,o. rewrite (Dead j o G Life). auto.
  - exact (ends_aligned _ _ _ _ _ H).
  - intros i a q I Q. destruct (boxes_on _ _ _ _ _ H i a q I (Box i a q I Q)) as [Space Unique].
    split.
    + intros d o x D. unfold in_array. rewrite (proj2 (Agree d D)). exact (Space d o x D).
    + intros d y z D B. exact (Unique d y z D (Box d y z D B)).
  - exact (special_headers _ _ _ _ _ H).
  - exact (special_unique _ _ _ _ _ H).
  - intros x X i r I F. destruct (special_space _ _ _ _ _ H x X i r I F) as (A & B & Q).
    split; [exact A|]. split; [unfold in_array; now rewrite (proj2 (Agree i I))|].
    intros a q T. exact (Q a q (Box i a q I T)).
Qed.

(** The helper reads no payload to return the pointer. A zero-length
    source passes on the root's capability without authorizing a write. *)
Lemma effect extra ge site xs m p : In p extra -> LocatedMemory.canonical_memory m ->
  Abi.result_ret (site_result site) = RClass Syntax.P -> LocatedMemory.pointer_bound p ->
  OpenIR.E_roots extra ge site xs m (Ret (WPtr p)) m.
Proof.
  intros Root Canon Sig Bound. unfold OpenIR.E_roots.
  destruct (site_result site) as [|n k|ds]; try discriminate. injection Sig as ->.
  exists [],m,[mkSpan p 0],[],[],[WPtr p]. split; [constructor|].
  split; [intros s [<-|[]]; apply OpenIR.global_cap,in_or_app; now left|].
  split; [intros b []|]. split; [apply local_effect_refl|]. split; [exact Canon|].
  split; [repeat split; apply Bound|]. constructor; [|constructor].
  right. left. exists (mkSpan p 0). split; [now left|reflexivity].
Qed.

(** The provider accounts for private storage at entry, before it sees
    the result machine. It also proves that the helper obeys the calling
    convention and preserves the world's history. The caller may already
    hold any of these objects, including the one the getter returns. *)
Definition success w F D inner k m v p :=
  let W := rebind w D in let s := outer F in let u := call_machine inner in let K := kept F in
  exists P ro arr b r, let J := promote K P in
  (forall i, K i -> ro i = readonly F i /\ arr i = arrays F i) /\
  (forall i o, object_region i (m_regions m) = Some o -> r_life o = Freed -> ro i = readonly F i) /\
  ProviderReply.private_part s K P m ro arr u /\
  protected_apart W s J m arr u /\ shadow_rules W s J m arr u /\
  P b /\ object_region b (m_regions m) = Some r /\ r_life r = Live /\ ptr_cap p = object_cap b (ro b) /\
  mapped v = mapped u /\ private_change s u v /\ word_at v (tls s) = limit s /\
  (forall n g flag, data_cache w n = Some (g,flag) -> forall x, address g <= x < address g + 16 -> bytes v x = bytes u x) /\
  metadata_kept w u v /\ represents_memory w v m /\ lock_state w (bytes v) (tls s) = released /\
  get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = ptr_addr p /\ get_reg S64 RCX v = Values.addr b /\
  SelectFramed.restored inner k v /\ SelectInv.callers_linked W s u v /\
  SelectFramedSafety.returned_slots W F inner v J m /\ SelectRetained.holds D W inner m v J ro arr.

(** The manifest fixes the key and result class. Each registered caller
    must get either a live pointer or a permitted runtime stop. This lets
    the provider abort if an earlier caller freed the object. *)
Theorem getter {count : nat} extra (raw : Fin.t count -> file) V providers
    (library : Fin.t count -> LibraryOffer.manifest) i caller origin how name spec p :
  let A := NextChoice.image raw (DirectManifest.owner providers) V i in
  let w := active_world V i caller in let key := LibraryMixed.key name spec in
  library i name = Some spec -> LibraryMixed.result spec = RClass Syntax.P -> In p extra ->
  (forall site b xs m k u F thread D,
    DeliveryDesign.entry w (addr A) (env A) (LibraryChoice.named library i name) (program A) origin how site b xs m k u F ->
    let inner := invoke b xs m u k in registered_at w thread inner F D ->
    match call_helper (rt A) key u with
    | Some v => success w F D inner k m v p
    | None => exists why, helper_stop (rt A) key u = Some why /\ SelectFile.runtime_exception (RuntimeStop key why) u
    end) ->
  LinkedRequests.contract (extra:=extra) raw V providers library i caller origin how (LinkedRequests.Fast name).
Proof.
  intros A w key Row Ptr Root Run site b xs m k u F thread D Entry inner Reg.
  specialize (Run site b xs m k u F thread D Entry Reg).
  destruct Entry as ((r & Found & _ & Key & _ & Result & _) & _ & _ & _ & _ & _ & Sig & _ & Cont & _ & _ & _ & Enter & _).
  unfold LibraryChoice.named in Found. destruct (term_eqb (site_name site) name) eqn:E; [|discriminate].
  apply term_eqb_eq in E. rewrite Row in Found. injection Found as <-. rewrite E in Key.
  unfold DeliveryDesign.answer. rewrite Key. fold key A w. destruct (call_helper (rt A) key u) as [v|]; [|exact Run].
  destruct Enter as (_ & _ & _ & Back & _ & _ & TLS & _ & Heap & Lock & _ & _ & _ & Canon & _).
  destruct Heap as [Hist _ _ Storage Cache _ _ Meta].
  destruct Run as (P & ro & arr & d & r & Agree & Dead & Private & Apart & Shadows & B & At & Live & Cap &
    Map & Change & Limit & CacheBytes & MetaBytes & Next & Released & Ok & Raw & Lower & Rest & Links & Slots & Held).
  refine (ProviderReply.receive extra w (env A) site xs m F D inner k v m P ro arr p d r
    (remap _ _ _ _ _ _ _ _ Storage Agree Dead) Private Apart Shadows _ _ Released Next _
    (SelectRetained.keep_metadata _ _ _ _ Meta MetaBytes) B At Live Cap _ Ok Raw Lower (eq_sym Cont) Rest Links _ Limit Slots Held _).
  - exists (call_machine inner). split; [reflexivity|]. split; [exact Map|]. split; [exact Change|now left].
  - now rewrite <- TLS.
  - assert (Same : cache_state w (kept F) m (readonly F) v).
    { eapply SelectRetained.cache_unchanged; [exact Cache|]. intros n g f G x X. split; [exact (CacheBytes n g f G x X)|now rewrite Map]. }
    intros n g f G a base. destruct (Same n g f G) as (L & H & Hit).
    split; [exact L|]. split; [exact H|]. intros X Y.
    destruct (Hit X Y) as (Word & Aux & I & Flag & Obj).
    exact (conj Word (conj Aux (conj (or_introl I) (conj (eq_trans (proj1 (Agree _ I)) Flag) Obj)))).
  - change (fn_ret (callee b) = RClass Syntax.P). congruence.
  - rewrite Map. exact Back.
  - apply effect; [exact Root|exact Canon|congruence|]. unfold LocatedMemory.pointer_bound.
    rewrite <- Raw. exact (get_reg_range S64 RDX v).
Qed.
