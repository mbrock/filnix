(** The helper advances the cursor before the processor reads the
    argument. The list and the argument can overlap. We therefore
    take the authority from the old list and the value from the new
    memory, just as the IR does. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Coverage.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks
  Amd64NativeHeap Amd64Shadow Amd64Aux Amd64PointerCheck Located SelectFootprint SelectTerms SelectScalar
  SelectShadow SelectRep SelectRetained.
Import ListNotations.
Local Open Scope Z_scope.

Section Read.
Context (m : mem) (p : ptr).
Let a := align_up (load_bytes m (ptr_addr p) 8) 8.
Let cap := aux_at m (ptr_addr p).

Lemma advanced k n x next : (k = W \/ (k = L \/ k = Double) \/ k = P) -> va_cell k = Some (n,8) ->
  va_arg_res k p m = Some (RVal x,next) ->
  access_res m a cap n Read 8 = Some ok /\ next = store_bytes m (ptr_addr p) 8 (a+n) /\
  x = if class_eqb k P then WPtr (mkPtr (load_bytes next a n) (aux_at next a)) else WInt (load_bytes next a n).
Proof.
  intros Kind Size Get. unfold va_arg_res in Get.
  destruct (access_res _ _ _ _ _ _) as [[[]| |]|] eqn:List; try discriminate Get.
  rewrite Size in Get. destruct Kind as [->|[[->| ->]| ->]]; injection Size as <-;
    cbn [class_width width_bytes ptr_addr ptr_cap store_res] in Get; fold (align_up (load_bytes m (ptr_addr p) 8) 8) in Get; fold a cap in Get;
    destruct (access_res m a cap _ Read 8) as [[[]| |]|] eqn:Cell; try discriminate Get;
    destruct (access_res _ _ _ _ Write _) as [[[]| |]|] eqn:WriteList; try discriminate Get;
    injection Get as <- <-; repeat split.
Qed.

Context (K : SelectFootprint.tracked) (ro : oid -> bool) (arrays : oid -> Z) (v : machine) (base : oid)
  (Heap : heap_on K m ro arrays v) (Kept : K base) (Lower : cap = object_cap base (ro base)).

Lemma cursor_root n t u : m_regions t = m_regions m -> access_res m a cap n Read 8 = Some ok ->
  lower_on K t ro u (addr base) cap.
Proof.
  intros Regions Pass. rewrite Lower in Pass |- *. left. left. split; [|right; now exists base].
  destruct (object_region base (m_regions m)) as [r|] eqn:Found.
  - apply (RegionRoot _ _ _ r). now rewrite Regions.
  - unfold access_res,object_cap in Pass. destruct (ro base); cbn [cap_access_res] in Pass; rewrite Found in Pass; discriminate.
Qed.

(** The list operand identifies the cursor even when the frame has no
    other pointer to the cell. Its [[capability]] authorizes one read. *)
Lemma payload e q label rest j d k n x next :
  lookup q e = Some (WPtr p) -> (k = W \/ (k = L \/ k = Double) \/ k = P) -> va_cell k = Some (n,8) ->
  va_arg_res k p m = Some (RVal x,next) ->
  cursor_read (Exec label (Let d k VaArg [Tmp q] :: rest) j) e m a n Read.
Proof.
  intros Lookup Kind Size Get. destruct (advanced _ _ _ _ Kind Size Get) as (Pass & _).
  split; [reflexivity|]. exists label,d,k,q,rest,j,p,x,next.
  split; [reflexivity|]. split; [exact Lookup|]. split; [exact Size|]. split; [exact Get|]. split; [reflexivity|].
  eapply retained_grants; [exact Heap|exact (cursor_root _ _ _ eq_refl Pass)| |exact (cap_access_align_one _ _ _ _ _ _ Pass)].
  destruct Kind as [->|[[->| ->]| ->]]; injection Size as <-; vm_compute; easy.
Qed.

(** When the packet has an [[aux]] array, the caller reads the word
    beside the pointer. An even word holds the [[lower]] directly, so
    the caller skips the extra load that a boxed pointer would need. *)
Lemma pointer_slot c x next t : va_arg_res P p m = Some (RVal x,next) ->
  private_heap (call_machine c) K next ro arrays t ->
  exists lw, x = WPtr (mkPtr (read_at S64 (bytes t) a) (aux_at next a)) /\
    accessible S64 a t = true /\ lower_on K next ro t lw (aux_at next a) /\
    ((arrays base = 0 /\ lw = 0 /\ aux_at next a = CNone) \/
     let slot := arrays base + (a-addr base) in
     arrays base <> 0 /\ 0 < slot < size_modulus S64 /\ accessible S64 slot t = true /\
     let tag := read_at S64 (bytes t) slot in
     lw = resolved t tag /\ entry_lower t tag lw /\
     ((tag mod 2 =? 0) = false -> forall u, bytes u = bytes t -> mapped u = mapped t ->
        FileCall.owned c next u (tag-1+8) 8 Read) /\
     forall u, bytes u = bytes t -> mapped u = mapped t -> FileCall.owned c next u slot 8 Read).
Proof.
  intros Get Private.
  destruct (advanced _ _ _ _ (or_intror (or_intror eq_refl)) eq_refl Get) as (Pass & -> & ->).
  set (after := store_bytes _ _ _ _) in *.
  pose proof (Private t eq_refl ltac:(intros; now split)) as After.
  pose proof (cursor_root 8 after t eq_refl Pass) as Root.
  change (access_res after a cap 8 Read 8 = Some ok) in Pass.
  destruct (retained_load _ _ _ _ _ _ _ _ _ _ _ S64 After Root (Z.le_refl _) Pass) as [Map Data].
  destruct (retained_range _ _ _ _ _ _ _ _ 8 _ _ After Root ltac:(lia) Pass) as (id & obj & Same & _ & Found & Lo & Hi & Cap).
  assert (id = base) by exact (cap_identity _ _ _ _ (eq_trans (eq_sym Cap) Lower)). subst id.
  destruct (array_on _ _ _ _ _ After _ _ Kept Found) as [_ Array].
  destruct (retained_shadow _ _ _ _ _ _ _ _ _ _ After Root Lower (Z.le_refl _) Pass) as (lw & Ref & LowerWord & Slot).
  exists lw. split; [now rewrite Data|]. split; [exact Map|]. split; [exact LowerWord|].
  unfold shadow_at in Ref. rewrite Array in Ref. cbn zeta in Ref.
  destruct Slot as [Zero|[NZ Eq]].
  - left. rewrite Zero in Ref. split; [exact Zero|]. split; [exact (proj2 Ref)|].
    pose proof (shadows_on _ _ _ _ _ After _ _ Kept Found a (conj Lo (conj Hi (access_aligned _ _ _ _ _ _ Pass)))) as Empty.
    unfold shadow_on in Empty. rewrite Zero in Empty. exact (proj1 Empty).
  - right. rewrite (proj2 (Z.eqb_neq _ _) NZ) in Ref. destruct Ref as (_ & Range & Access & Entry).
    assert (Positive : 0 <= arrays base) by (rewrite <- Array; unfold aux_address; apply Z.mod_pos_bound; lia).
    split; [exact NZ|]. split; [lia|]. split; [exact Access|]. split; [exact Eq|]. split; [exact Entry|]. split.
    { exact (box_owned c _ _ _ _ t base obj a Private Kept Found
        (conj Lo (conj Hi (access_aligned _ _ _ _ _ _ Pass))) NZ). }
    intros u Bytes Pages. do 4 right. left. exists base,obj. split; [exact Found|]. split.
    + exists K,ro,arrays. split; [apply (Private u Pages)|exact Kept].
      intros y Away. split; [now rewrite Bytes|now rewrite Pages].
    + unfold arrays_of. rewrite Bytes,Array. lia.
Qed.
End Read.
