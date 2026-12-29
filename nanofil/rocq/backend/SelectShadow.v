(** A pointer load reads the address from the object and the [[lower]]
    from its [[aux]] array. The collector may have replaced a freed
    object's lower. We keep the word that the processor actually reads
    and relate it to the [[capability]] that the IR remembers. *)

From Stdlib Require Import ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks
  Amd64Aux Amd64Shadow Amd64Published Amd64PointerCheck Amd64NativeHeap
  Located SelectTerms SelectFootprint SelectRep SelectScalar SelectRetained.
Local Open Scope Z_scope.

Lemma cap_identity i d f g : object_cap i f = object_cap d g -> i = d.
Proof. destruct f,g; cbn; congruence. Qed.

Lemma retained_shadow K m ro arrays v base c a n rights :
  heap_on K m ro arrays v -> lower_on K m ro v (addr base) c ->
  c = object_cap base (ro base) ->
  8 <= n -> access_res m a c n rights 8 = Some ok ->
  exists lw, shadow_at v (addr base) a lw /\ lower_on K m ro v lw (aux_at m a) /\
    (arrays base = 0 \/ arrays base <> 0 /\ lw = resolved v (read_at S64 (bytes v) (arrays base + (a-addr base)))).
Proof.
  intros Heap Root Identity Size Pass.
  destruct (retained_range _ _ _ _ _ _ _ _ n _ _ Heap Root ltac:(lia) Pass)
    as (i & obj & Same & Keep & Found & Low & High & Cap).
  assert (i = base) by exact (cap_identity _ _ _ _ (eq_trans (eq_sym Cap) Identity)). subst i.
  destruct (array_on _ _ _ _ _ Heap _ _ Keep Found) as [Map Eq].
  assert (Pos : pointer_position (addr base) obj a).
  { split; [exact Low|]. split; [lia|exact (access_aligned _ _ _ _ _ _ Pass)]. }
  pose proof (shadows_on _ _ _ _ _ Heap _ _ Keep Found a Pos) as Shadow.
  unfold shadow_on in Shadow. unfold shadow_at. rewrite Eq. cbn zeta.
  destruct (arrays base =? 0) eqn:Null.
  - exists 0. rewrite (proj1 Shadow). split; [now split|]. split.
    + left. left. split; [constructor|now left].
    + left. now apply Z.eqb_eq.
  - destruct Shadow as (Lo & Hi & Read & Pair & Even & Lower).
    exists (resolved v (read_at S64 (bytes v) (arrays base + (a-addr base)))). split.
    + split; [exact Map|]. split; [lia|]. split; [exact Read|]. unfold entry_lower,resolved.
      unfold pair_entry in Pair. destruct (_ =? 0) in Pair |- *; [reflexivity|].
      destruct Pair as (LowQ & _ & HighQ & _ & Access & _). split; [lia|now split].
    + split; [exact Lower|]. right. split; [now apply Z.eqb_neq|reflexivity].
Qed.

(** The low bit selects a [[box]] whose second word belongs to this
    particular pointer slot. Register moves do not affect that choice. *)
Lemma box_owned c K m ro arrays v base obj a :
  private_heap (call_machine c) K m ro arrays v -> K base -> object_region base (m_regions m) = Some obj ->
  Amd64Published.pointer_position (addr base) obj a -> arrays base <> 0 ->
  let tag := read_at S64 (bytes v) (arrays base + (a-addr base)) in
  (tag mod 2 =? 0) = false -> forall u, bytes u = bytes v -> mapped u = mapped v ->
  FileCall.owned c m u (tag-1+8) 8 Read.
Proof.
  intros Private B F P NZ tag Odd u Bytes Map. pose proof (Private v eq_refl ltac:(intros; now split)) as H.
  pose proof (shadows_on _ _ _ _ _ H _ _ B F a P) as S. unfold shadow_on in S.
  rewrite (proj2 (Z.eqb_neq _ _) NZ) in S. destruct S as (_ & _ & _ & Pair & _).
  unfold pair_entry in Pair. fold tag in Pair. rewrite Odd in Pair. destruct Pair as (_ & Align & _).
  do 5 right. left. split; [reflexivity|]. split; [reflexivity|]. exists K,ro,arrays,base,a,(tag-1).
  split; [|split; [exact B|split; [|reflexivity]]].
  - apply (Private u Map). intros y _; now rewrite Bytes,Map.
  - exists obj. split; [exact F|]. split; [exact P|]. split; [exact NZ|]. split; [exact Align|]. rewrite Bytes. unfold tag. lia.
Qed.

(** The shadow slot has the same offset as the address word in the
    object. A successful check therefore bounds the indexed access
    even though the IR pointer grants access only to the payload. *)
Lemma shadow_owned w md c l v K ro arrays base cap a n rights al u {need} :
  retained_on w md c l v K ro arrays -> lower_on K (lc_mem l) ro v (addr base) cap ->
  cap = object_cap base (ro base) ->
  8 <= n -> access_res (lc_mem l) a cap n rights al = Some ok ->
  arrays base <> 0 -> bytes u = bytes v -> mapped u = mapped v ->
  FileCall.owned c (lc_mem l) u (arrays base + (a-addr base)) 8 need.
Proof.
  intros H Root Identity Size Pass NZ Bytes Map.
  pose proof (retained_heap _ _ _ _ _ _ _ _ H) as Heap.
  destruct (retained_range _ _ _ _ _ _ _ _ n _ _ Heap Root ltac:(lia) Pass)
    as (i & obj & Same & Keep & Found & Low & High & Cap).
  assert (i = base) by exact (cap_identity _ _ _ _ (eq_trans (eq_sym Cap) Identity)). subst i.
  destruct (array_on _ _ _ _ _ Heap _ _ Keep Found) as [_ Eq].
  right. right. right. right. left. exists base,obj. split; [exact Found|]. split.
  - exists K,ro,arrays. split; [|exact Keep]. apply (objects_at _ _ _ _ _ _ _ _ H u Map).
    intros x _. now rewrite Bytes,Map.
  - unfold arrays_of. rewrite Bytes,Eq. lia.
Qed.
