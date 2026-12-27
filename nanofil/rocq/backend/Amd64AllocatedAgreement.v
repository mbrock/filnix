(** The register allocator reasons about a table of numbered
    temporaries. The IR evaluator reasons about names. We connect
    their states across a checked integer load or store by using
    the homes in the selected native context. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Checks Amd64Access Amd64RawLoad Amd64RawStore Amd64IR Amd64Pair
  Amd64AllocatedHome Amd64AllocatedPair Amd64AllocatedLoad Amd64AllocatedStore
  Amd64AllocatedState Amd64AllocatedSpill Amd64AllocatedChoice.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The live set

    The allocator reads one machine word at each live index.
    A pointer occupies one such word for the address. We read
    its [[lower]] bound separately from the root in the frame. *)

Definition live_state rc names cm rm live tenv (e : env) s :=
  (forall i, In i live -> value_index cm i) /\
  RegsProof.state_agrees rm (computed_slot_of rc names) live tenv (allocator_view s) /\
  forall i n v, In i live -> nth_error names i = Some n ->
    lookup n e = Some (WInt v) -> tenv i = wrap S64 v.

Definition live_pointer rc names live (tenv : nat -> Z) s p a base :=
  (exists i, In i live /\ nth_error names i = Some p /\ tenv i = a) /\
  exists root, slot (rc_cx rc) (KLower (KTmp p)) = Some root /\
    read_at S64 (bytes s) (slot_address root s) = base.

Lemma live_pointer_home rc names cm rm live tenv e s p a base :
  value_homes rc names cm rm -> live_state rc names cm rm live tenv e s ->
  live_pointer rc names live tenv s p a base -> allocated_pointer rc s p a base.
Proof.
  intros Homes [Typed [Agree _]] [Address Root]. split; [|exact Root].
  exact (live_word _ _ _ _ _ _ _ _ _ Homes Typed Agree Address).
Qed.

Lemma live_represents rc names cm rm live tenv e s :
  value_homes rc names cm rm -> live_state rc names cm rm live tenv e s ->
  allocated_represents rc (live_names names live) e s.
Proof.
  intros Homes [Typed [Agree Values]].
  exact (allocator_represents _ _ _ _ _ _ _ _ (Homes live Typed) Agree Values).
Qed.

(** The evaluator binds the checked pointer. That binding has
    proof class, so it adds no integer to the live set. *)
Local Lemma live_checked rc names cm rm live tenv e s q a c :
  live_state rc names cm rm live tenv e s ->
  live_state rc names cm rm live tenv (put q (WPtr (mkPtr a c)) e) s.
Proof.
  intros [Typed [Agree Values]]. split; [exact Typed|]. split; [exact Agree|].
  intros i n v Here Name Value. rewrite lookup_put_name in Value.
  destruct (name_eqb n q); [discriminate|]. now apply (Values i n).
Qed.

(** ## Writing a destination

    The destination may reuse the home of a dying temporary.
    Every other index needed after the write must have been live
    before it and must occupy a different home. *)

Lemma live_written rc names cm rm before after tenv e s u d index l v :
  slots_laid_out (rc_cx rc) ->
  value_homes rc names cm rm ->
  value_index cm index -> nth_error names index = Some d ->
  incl (RegsProof.live_without index after) before ->
  RegsProof.dest_no_collision rm (computed_slot_of rc names) index after ->
  live_state rc names cm rm before tenv e s ->
  home_written rc s u d l v ->
  live_state rc names cm rm after (RegsProof.tenv_set tenv index v) (put d (WInt v) e) u.
Proof.
  intros Layout Homes Typed Name Kept Apart [Old [Agree Values]] Write.
  assert (Previous : forall i, In i after -> i <> index -> In i before).
  { intros i Here Other. apply Kept, filter_In. split; [exact Here|].
    now apply negb_true_iff, Nat.eqb_neq. }
  assert (New : forall i, In i after -> value_index cm i).
  { intros i Here. destruct (Nat.eq_dec i index) as [->|Other]; [exact Typed|].
    now apply Old, Previous. }
  pose proof (value_home _ _ _ _ _ _ Homes Typed Name) as Dest.
  assert (Initial : RegsProof.state_agrees rm (computed_slot_of rc names)
      (RegsProof.live_without index after) tenv (allocator_view s)).
  { intros i Here. now apply Agree, Kept. }
  pose proof (allocator_load_agrees _ _ _ _ _ _ _ _ _ _ _ _ Layout Dest
              (Homes after New) Write Apart Initial) as Updated.
  split; [exact New|]. split; [exact Updated|].
  intros i n x Here At Value. rewrite lookup_put_name in Value.
  destruct (name_eqb n d) eqn:Eq.
  - apply term_eqb_eq in Eq. subst n. injection Value as <-.
    rewrite <- (Updated i Here). apply (allocator_word _ _ _ _ _ _ _
      (value_home _ _ _ _ _ _ Homes (New i Here) At)).
    exists l. split; [exact (written_location _ _ _ _ _ _ Write)|].
    rewrite (written_value _ _ _ _ _ _ Write). symmetry. apply wrap_small.
    apply (allocated_word_range rc u d). exists l. split.
    + exact (written_location _ _ _ _ _ _ Write).
    + exact (written_value _ _ _ _ _ _ Write).
  - unfold RegsProof.tenv_set. destruct (Nat.eqb i index) eqn:Same.
    + apply Nat.eqb_eq in Same. subst i. rewrite Name in At. injection At as <-.
      now rewrite term_eqb_refl in Eq.
    + apply Nat.eqb_neq in Same. now apply (Values i n x (Previous i Here Same)).
Qed.

(** ## Checked loads and stores

    Both results compare the same two steps of the evaluator
    with the selected machine instructions. The postcondition
    records agreement on success. A trap leaves the bytes and
    all registers used by the allocator unchanged. *)

Lemma allocated_post ge cfg b rest j e m first raw rt hs rc i s
    verdict failure e' m' post next :
  allocated_pair_agrees ge cfg b rest j e m first raw rt hs rc i s
    verdict failure e' m' post ->
  (forall u trace, verdict = Some ok -> post u trace -> next u trace) ->
  allocated_pair_agrees ge cfg b rest j e m first raw rt hs rc i s
    verdict failure e' m' next.
Proof.
  intros Run Strengthen single proofs. specialize (Run single proofs).
  unfold agree in *. destruct verdict as [[[]|why|why]|]; try exact Run.
  destruct Run as [IR [u [trace [Native Result]]]].
  split; [exact IR|]. exists u,trace. split; [exact Native|]. now apply Strengthen.
Qed.

Local Arguments allocated_post {ge cfg b rest j e m first raw rt hs rc i s
    verdict failure e' m' post next} _ _.
Local Arguments live_pointer_home {rc names cm rm live tenv e s p a base} _ _ _.
Local Arguments live_represents {rc names cm rm live tenv e s} _ _.
Local Arguments live_checked {rc names cm rm live tenv e s} q a c _.
Local Arguments live_written {rc names cm rm before after tenv e s u d index l v} _ _ _ _ _ _ _ _.

Theorem live_load_pair ge cfg b rest j e m p q earlier side d rt hs rc i s
    a base c names cm rm before after tenv index t k z n rights al :
  let cx := rc_cx rc in
  let size := Z.of_nat (size_bytes z) in
  let offsets := computed_slot_of rc names in
  integer_load t k = Some z ->
  supported_check n al -> size <= n -> Validate.rights_allow rights Read = true ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  value_homes rc names cm rm -> live_state rc names cm rm before tenv e s ->
  live_pointer rc names before tenv s p a base -> heap_operand cx s m a n base c side ->
  value_index cm index -> nth_error names index = Some d ->
  incl (RegsProof.live_without index after) before ->
  RegsProof.dest_no_collision rm offsets index after ->
  let e' := put q (WPtr (mkPtr a c)) e in
  let val := loaded_integer t k (load_bytes m a size) in
  let out := put d (WInt val) e' in
  allocated_pair_agrees ge cfg b rest j e m (aligned_test p q earlier side n rights al)
    (Let d k (RawLoad t 0) [Tmp q]) rt hs rc i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al) out m
    (fun u trace => trace = [] /\ mapped u = mapped s /\
       home_written rc s u d (numbered_location rm offsets index) val /\
       live_state rc names cm rm after (RegsProof.tenv_set tenv index val) out u).
Proof.
  intros cx size offsets Width N Size Allow Env Layout E F Homes Initial Ptr Obj
    Typed Name Kept Apart e' val out.
  pose proof (value_home _ _ _ _ _ _ Homes Typed Name) as Dest.
  pose proof (live_pointer_home Homes Initial Ptr) as Address.
  refine (allocated_post
    (allocated_load_pair ge cfg b rest j e m p q earlier side d rt hs rc i s
      a base c (live_names names before) (numbered_location rm offsets index) t k z n rights al
      Width N Size Allow Env Layout E F Address Obj _) _).
  - intro Access. split; [|exact Dest]. exact (live_represents Homes Initial).
  - intros u trace _ [Silent [Write [Map _]]].
    split; [exact Silent|]. split; [exact Map|]. split; [exact Write|].
    exact (live_written Layout Homes Typed Name Kept Apart
             (live_checked q a c Initial) Write).
Qed.

Local Lemma heap_write_outside cx s m a n base c side rights al z val :
  heap_operand cx s m a n base c side ->
  access_res m a c n rights al = Some ok ->
  Z.of_nat (size_bytes z) <= n ->
  forall x, regs s RBP - cx_size cx <= x < regs s RBP ->
    write_at z (bytes s) a val x = bytes s x.
Proof.
  intros Obj Access Width x Frame.
  destruct Obj as [|base r ro side Header Region [Apart _] Prior]; [discriminate|].
  pose proof (access_bounds _ _ _ _ _ _ _ _ Region Access) as Bounds.
  apply write_bytes_outside. lia.
Qed.

Theorem live_store_pair ge cfg b rest j e m p q earlier side v rt hs rc i s
    a base c names cm rm live tenv w k z val n rights al :
  let cx := rc_cx rc in
  let size := Z.of_nat (size_bytes z) in
  integer_store_size w = Some z -> width_value_class w = Some k ->
  supported_check n al -> size <= n -> Validate.rights_allow rights Write = true ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  value_homes rc names cm rm -> live_state rc names cm rm live tenv e s ->
  live_pointer rc names live tenv s p a base -> heap_operand cx s m a n base c side ->
  let e' := put q (WPtr (mkPtr a c)) e in
  (access_res m a c n rights al = Some ok ->
    operand_live (live_names names live) v /\ value_x ge e' k v = Some (WInt val)) ->
  let m' := store_bytes m a size val in
  allocated_pair_agrees ge cfg b rest j e m (aligned_test p q earlier side n rights al)
    (RawStore w 0 v (Tmp q)) rt hs rc i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al) e' m'
    (fun u trace => trace = [] /\ scratch_only s u /\
       live_state rc names cm rm live tenv e' u /\
       (forall x, bytes u x = write_at z (bytes s) a val x) /\
       (forall x, bytes s x = m_bytes m x -> bytes u x = m_bytes m' x)).
Proof.
  intros cx size Width K N Size Allow Env Layout E F Homes Initial Ptr Obj e' Source m'.
  pose proof (live_pointer_home Homes Initial Ptr) as Address.
  refine (allocated_post
    (allocated_store_pair ge cfg b rest j e m p q earlier side v rt hs rc i s
      a base c (live_names names live) w k z val n rights al
      Width K N Size Allow Env Layout E F Address Obj _) _).
  - intro Access. split; [|now apply Source]. exact (live_represents Homes Initial).
  - intros u trace Access [Silent [Scratch [_ [Bytes Memory]]]].
    split; [exact Silent|]. split; [exact Scratch|]. split; [|now split].
    destruct (live_checked q a c Initial) as [Typed [Agree Values]].
    split; [exact Typed|]. split; [|exact Values].
    refine (allocator_store_agrees _ _ _ _ _ _ _ _ Layout (Homes live Typed) Scratch _ Agree).
    intros x Frame. rewrite Bytes.
    exact (heap_write_outside cx s m a n base c side rights al z val Obj Access Size x Frame).
Qed.
