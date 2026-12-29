(** A pointer store writes a [[lower]] word to the shadow
    array before it writes the address to the object.
    Both writes must use the offset that the access check
    approved. We describe what the caller supplies about
    the array and what the checker learns from that check. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory Validate Runtime Coverage.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Checks Amd64Flow Amd64NativeHeader Amd64NativeObject Amd64NativeHeap
  Amd64PointerCheck Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditSpans Amd64AuditAccess Amd64AuditShadowLayout
  Amd64AuditDecode.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The destination object

    A span can authorize an eight-byte write anywhere
    inside a larger checked interval. We keep the original
    root so that the shadow write has to use the array
    of this very object. *)

Definition write_grant a w root p :=
  In root (root_registers a) /\
  access_res (objects w) p (authority w root) 8 Write 8 = Some ok.

Definition write_span root start c :=
  gpr_eqb root (claim_root c) && covers start 8 Write 8 c.

Definition write_root k :=
  match known_reg (words k) RCX, known_reg (words k) RAX with
  | Some (Origin root d),Some start =>
      if (d =? 0) && existsb (write_span root start) (claims k)
      then Some root else None
  | _,_ => None
  end.

Lemma write_span_sound a w root start c :
  well_placed a w -> claim_holds a w c -> write_span root start c = true ->
  write_grant a w root (word_of (initial w) start).
Proof.
  intros Layout Claim Test. unfold write_span in Test.
  rewrite andb_true_iff, gpr_eqb_eq in Test. destruct Test as [-> Test].
  destruct start as [src d], c as [|r [base lo] n need al]; [discriminate|].
  destruct Claim as (Root & _ & _ & _ & Pass).
  split; [exact Root|]. cbn [covers] in Test.
  rewrite !andb_true_iff, gpr_eqb_eq, !Z.leb_le, !Z.ltb_lt, !Z.eqb_eq in Test.
  destruct Test as (((((((<- & Begin) & End) & Size) & Positive) & Align) & Delta) & Rights).
  apply (cap_access_covered _ _ (get_reg S64 src (initial w)) lo (lo+n) need al d
    _ _ _ (addresses_fit _ _ Layout)); try assumption.
  now replace (lo+n-lo) with n by lia.
Qed.

Lemma write_root_sound a w k v root :
  well_placed a w -> holds_all a w k v -> write_root k = Some root ->
  get_reg S64 RCX v = root_word w root /\ write_grant a w root (get_reg S64 RAX v).
Proof.
  intros Layout Known Test. unfold write_root in Test.
  destruct (known_reg (words k) RCX) as [[r d]|] eqn:Base; [|discriminate].
  destruct (known_reg (words k) RAX) as [start|] eqn:Address; [|discriminate].
  destruct (_ && _) eqn:Matched; [|discriminate]. injection Test as <-.
  rewrite andb_true_iff, Z.eqb_eq, existsb_exists in Matched.
  destruct Matched as (-> & c & Member & Coverage).
  split; [exact (root_in_register _ _ _ _ _ Known Base)|].
  destruct Known as (_ & Regs & _ & Claims).
  rewrite (holds_reg _ _ _ Regs _ _ Address).
  exact (write_span_sound _ _ _ _ _ Layout (proj1 (Forall_forall _ _) Claims c Member) Coverage).
Qed.

Lemma write_region a w root p :
  well_placed a w -> write_grant a w root p ->
  exists obj,
    object_region (root_id w root) (m_regions (objects w)) = Some obj /\
    root_word w root <= p /\ p + 8 <= r_end obj /\ p mod 8 = 0.
Proof.
  intros Layout (Root & Pass). pose proof (access_aligned _ _ _ _ _ _ Pass) as Aligned.
  rewrite (payload_grant _ _ _ _ _ _ Layout Root Pass) in Pass.
  unfold access_res, cap_access_res in Pass.
  destruct (object_region _ _) as [obj|] eqn:Region; [|discriminate].
  destruct ((_ <=? _) && (_ <=? _)) eqn:Inside; [|discriminate].
  rewrite andb_true_iff, !Z.leb_le in Inside. rewrite (root_address _ _ _ Layout Root) in Inside. exists obj. tauto.
Qed.

(** ## Storage supplied by the caller

    Every object that can receive a pointer has an array.
    Each writable array is disjoint from the other arrays
    and from the boxes. The caller also gives us even
    lower words, since an odd word would designate a box. *)

Definition separate_shadow w storage b obj :=
  let lo := array_base storage (addr b) in
  let hi := lo + shadow_extent (addr b) obj in
  (forall c other, object_region c (m_regions (objects w)) = Some other -> b <> c ->
     array_base storage (addr c) <> 0 ->
     hi <= array_base storage (addr c) \/ array_base storage (addr c) + shadow_extent (addr c) other <= lo) /\
  (forall box, allocated_box storage box -> hi <= box \/ box + 16 <= lo).

Record store_layout a w storage : Prop := {
  store_metadata : shadow_layout a w storage;
  direct_inputs : forall r, In r (root_registers a) -> root_word w r mod 2 = 0;
  writable_array : forall root p, write_grant a w root p ->
    let b := root_word w root in
    array_base storage b <> 0 /\
    forall obj, object_region (root_id w root) (m_regions (objects w)) = Some obj ->
      separate_shadow w storage (root_id w root) obj
}.

Definition write_lower_input a w l :=
  l = 0 \/ exists r, In r (root_registers a) /\ l = root_word w r.

Definition lower_register a k :=
  match known_reg (words k) RSI with
  | Some (Origin r d) => (d =? 0) && existsb (gpr_eqb r) (root_registers a)
  | None => false
  end.

Lemma lower_register_sound a w k v :
  holds_all a w k v -> lower_register a k = true -> write_lower_input a w (get_reg S64 RSI v).
Proof.
  intros (_ & Regs & _) Test. unfold lower_register in Test.
  destruct (known_reg (words k) RSI) as [[r d]|] eqn:Source; [|discriminate].
  rewrite andb_true_iff, Z.eqb_eq, existsb_exists in Test.
  destruct Test as (-> & q & Root & Same). apply gpr_eqb_eq in Same as <-.
  right. exists r. split; [exact Root|]. now rewrite (holds_reg _ _ _ Regs _ _ Source), input_word.
Qed.

Lemma write_lower_input_sound a w storage l :
  well_placed a w -> store_layout a w storage -> write_lower_input a w l ->
  l mod 2 = 0 /\ exists c, native_root (objects w) (read_only w) l c.
Proof.
  intros Layout Metadata [->|(r & Root & ->)].
  - split; [reflexivity|]. eexists. constructor.
  - split; [exact (direct_inputs _ _ _ Metadata _ Root)|].
    eexists. exact (entry_roots _ _ Layout _ Root).
Qed.

(** ## The shadow destination

    The index register contains the wrapped difference
    between the primary address and its lower word.
    The earlier check and the array layout prove that
    the computed slot lies inside the designated array. *)

Definition shadow_destination v := indexed_target (mkAddress RDX 0) R8 v.

Definition store_address a w storage root v :=
  let b := root_word w root in
  let p := get_reg S64 RAX v in
  get_reg S64 RCX v = b /\ write_grant a w root p /\
  array_base storage b <> 0 /\ shadow_destination v = shadow_slot storage b p.

Lemma shadow_destination_exact a w storage v root :
  well_placed a w -> store_layout a w storage ->
  get_reg S64 RCX v = root_word w root -> write_grant a w root (get_reg S64 RAX v) ->
  get_reg S64 RDX v = array_base storage (root_word w root) ->
  get_reg S64 R8 v = wrap S64 (get_reg S64 RAX v - get_reg S64 RCX v) ->
  store_address a w storage root v.
Proof.
  intros Layout Metadata Lower Grant Base Index.
  destruct (write_region _ _ _ _ Layout Grant) as (obj & Found & Start & End & _).
  destruct (writable_array _ _ _ Metadata _ _ Grant) as [Present _].
  split; [exact Lower|]. split; [exact Grant|]. split; [exact Present|].
  unfold shadow_destination, indexed_target, effective_address.
  cbn [address_base address_displacement].
  rewrite Z.add_0_r, wrap_add_l, Index, wrap_add_r, Base, Lower.
  apply wrap_small.
  rewrite <- (root_address _ _ _ Layout (proj1 Grant)) in Present, Start |- *.
  pose proof (slot_bounds _ _ _ _ _ _ (store_metadata _ _ _ Metadata) Found Present Start End).
  unfold shadow_slot in *. change (size_modulus S64) with (2^64). lia.
Qed.

Definition isolated_slot w storage b slot :=
  (forall c other, object_region c (m_regions (objects w)) = Some other -> b <> c ->
     array_base storage (addr c) <> 0 ->
     slot+8 <= array_base storage (addr c) \/ array_base storage (addr c) + shadow_extent (addr c) other <= slot) /\
  (forall box, allocated_box storage box -> slot+8 <= box \/ box + 16 <= slot).

Lemma shadow_destination_zone a w storage v root :
  well_placed a w -> store_layout a w storage -> store_address a w storage root v ->
  metadata_zone a w (shadow_destination v) 8 /\
  isolated_slot w storage (root_id w root) (shadow_destination v).
Proof.
  intros Layout Metadata (_ & Grant & Present & At).
  destruct (write_region _ _ _ _ Layout Grant) as (obj & Found & Start & End & _).
  destruct (writable_array _ _ _ Metadata _ _ Grant) as [_ Unique].
  rewrite <- (root_address _ _ _ Layout (proj1 Grant)) in Present, At, Start.
  destruct (Unique _ Found) as [Arrays Boxes].
  destruct (array_zone _ _ _ (store_metadata _ _ _ Metadata) _ _ Found Present)
    as (Lo & Size & Hi & Stack & Thread & Objects).
  rewrite At. unfold isolated_slot, shadow_slot. unfold shadow_extent in *.
  split.
  - unfold metadata_zone. repeat (split; [lia|]).
    intros b reg Region. specialize (Objects _ _ Region). lia.
  - split.
    + intros b reg Region Other Nonzero. specialize (Arrays _ _ Region Other Nonzero). lia.
    + intros box Allocated. specialize (Boxes _ Allocated). lia.
Qed.

Lemma shadow_write_preserves a w v t p :
  well_placed a w -> metadata_zone a w p 8 -> mapped t = mapped v ->
  (forall x, x < p \/ p+8 <= x -> bytes t x = bytes v x) ->
  preserves a w v t /\ forall x, sp w - stack_depth a <= x < sp w -> bytes t x = bytes v x.
Proof.
  intros Layout (_ & _ & _ & Stack & _ & Objects) Map Outside.
  pose proof (stack_extent _ _ Layout).
  split; [|intros x Range; apply Outside; lia].
  constructor.
  - split; [exact Map|]. intros b reg Region x Range. apply Outside.
    specialize (Objects _ _ Region). lia.
  - intros x Range. apply Outside. lia.
  - intros b reg Region Protected x Range. apply Outside.
    specialize (Objects _ _ Region). lia.
Qed.
