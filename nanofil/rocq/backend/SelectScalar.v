(** A checked scalar access can use a smaller heap than the one the
    IR records. The [[capability]] that the instruction reads keeps
    its object in the machine heap. If the collector instead redirected
    a freed pointer, the empty replacement must fail the same check. *)

From Stdlib Require Import ZArith Bool Lia List.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Access Amd64NativeHeap SelectHeap SelectFootprint SelectRuntime
  Located LocatedNeed SelectDriver SelectRetained.
Local Open Scope Z_scope.

(** The full and retained heaps can use different permission maps.
    For a live operand, both maps read the same bit from the header. *)
Lemma consumed_lower K m ro arrays v old lw c :
  represents_headers m old v -> heap_on K m ro arrays v ->
  native_root m old lw c -> consumed K m c -> lower_on K m ro v lw c.
Proof.
  intros Headers Heap Root Need. left. destruct Root as [|b obj Found].
  - split; [constructor|now left].
  - assert (Live : K b) by (unfold object_cap in Need; destruct (old b); now destruct Need as [? [_ ?]]).
    pose proof (readonly_flag _ _ _ _ (Headers b obj Found)) as Before.
    pose proof (readonly_flag _ _ _ _ (headers_on _ _ _ _ _ Heap b obj Live Found)) as Now.
    rewrite <- Before, Now. split; [econstructor; exact Found|now right].
Qed.

(** A pointer that the current instruction reads belongs to the roots
    of the active frame. We need no information about dead homes. *)
Lemma retained_operand w md c l v K ro arrays old lw n p :
  retained_on w md c l v K ro arrays -> represents_headers (lc_mem l) old v ->
  native_root (lc_mem l) old lw (ptr_cap p) ->
  let fr := lc_frame l in needed (lf_fn fr) (lf_at fr) n ->
  read_temp (lo_place (layout_of md) (lf_fn fr)) (lf_store fr) n P = Some (WPtr p) ->
  lower_on K (lc_mem l) ro v lw (ptr_cap p).
Proof.
  intros H Headers Root fr Need Read.
  apply (consumed_lower _ _ _ _ _ _ _ _ Headers (retained_heap _ _ _ _ _ _ _ _ H) Root).
  apply (needed_at _ _ _ _ _ _ _ _ H fr (or_introl eq_refl) n p Need Read).
Qed.

(** A positive span cannot fit in an empty object. Thus a successful
    check identifies an original object whose bytes the heap still owns. *)
Lemma retained_range K m ro arrays v lw c a n r al :
  heap_on K m ro arrays v -> lower_on K m ro v lw c -> 0 < n ->
  access_res m a c n r al = Some ok ->
  exists obj, K lw /\ object_region lw (m_regions m) = Some obj /\ lw <= a /\ a+n <= r_end obj.
Proof.
  intros _ [[Root Live]|(b & obj & Found & _ & End & -> & _)] Positive Pass.
  - destruct Root as [|b obj Found]; [discriminate|]. exists obj.
    split; [destruct Live as [E|L]; [destruct (ro b); discriminate|exact L]|].
    split; [exact Found|exact (access_bounds _ _ _ _ _ _ _ _ Found Pass)].
  - rewrite (empty_access _ _ _ _ _ _ _ _ Found End Positive) in Pass. discriminate.
Qed.

(** The check can cover more bytes than the load. Only the bytes
    the processor reads have to contribute to the result. *)
Lemma retained_load K m ro arrays v lw c a n r al z :
  heap_on K m ro arrays v -> lower_on K m ro v lw c ->
  Z.of_nat (size_bytes z) <= n -> access_res m a c n r al = Some ok ->
  accessible z a v = true /\ read_at z (bytes v) a = load_bytes m a (Z.of_nat (size_bytes z)).
Proof.
  intros H Root Size Pass. assert (Pos : 0 < n) by (destruct z; cbn in Size; lia).
  destruct (retained_range _ _ _ _ _ _ _ _ _ _ _ H Root Pos Pass) as (obj & Live & Found & Lo & Hi).
  split.
  - apply all_mapped_spec. intros i R. apply (mapped_on _ _ _ _ _ H _ _ Live Found). lia.
  - pose proof (payload_on _ _ _ _ _ H _ _ Live Found) as Data.
    transitivity (read_at z (m_bytes m) a).
    + apply read_at_agree. intros i R. apply Data. lia.
    + apply read_at_load_bytes. intros i R. apply Data. lia.
Qed.

(** Loading the address and lower changes scratch registers but leaves
    the header intact. A null lower branches before any header read. *)
Theorem retained_check K m ro arrays v lw c cx u n r al :
  heap_on K m ro arrays v -> lower_on K m ro v lw c ->
  bytes u = bytes v -> mapped u = mapped v -> get_reg S64 RCX u = lw ->
  supported_check n al -> let k := mkKind n (rights_write r) al in
  exists pass, access_decision (access_res m (get_reg S64 RAX u) c n r al) = Some pass /\
    decides (access_check cx k) u (check_fail_label cx k) pass.
Proof.
  intros H [[Root Live]|(b & obj & Found & _ & End & -> & Cases)] B M L N k.
  - destruct Root as [|b obj Found].
    + exists false. split; [reflexivity|now apply null_check_fails].
    + apply (access_check_correct cx u m b obj (ro b) n r al); try assumption.
      apply (header_reloaded _ _ _ _ _ B M L). apply (headers_on _ _ _ _ _ H b obj); [|exact Found].
      destruct Live as [E|T]; [destruct (ro b); discriminate|exact T].
  - exists false. rewrite (empty_access _ _ _ _ _ _ _ _ Found End (proj1 (proj1 N))).
    split; [reflexivity|]. destruct Cases as [[-> Header]|[_ [Header _]]].
    + exact (empty_check cx u _ _ _ n r al (header_reloaded _ _ _ _ _ B M L Header) End N).
    + exact (empty_check cx u _ _ _ n r al (header_reloaded _ _ _ _ _ B M L Header) eq_refl N).
Qed.
