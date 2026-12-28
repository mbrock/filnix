(** What bytes should a sequence of word moves leave in
    memory? We use the ordinary IR interpreter. A load
    reads eight bytes from the current memory. A store
    writes the last value that a load produced. This order
    matters when the intervals overlap.

    The first check can also trap. Once it succeeds the
    validated displacements let every move use the same
    [[capability]]. No alignment stronger than one byte
    is required. *)

From Stdlib Require Import List String Bool ZArith Lia Relations.Relation_Operators.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Coverage Validate.
From Backend Require Import Amd64Word Amd64Memory Amd64ByteIRSteps
  Amd64WordMoves Amd64MovesValid Amd64MovesFuse.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Record buffer_state := BufferState {
  buffer_mem : Memory.mem;
  buffer_word : Z
}.

Definition move_at base st m :=
  let addr := base + displacement m in
  let before := buffer_mem st in
  match direction m with
  | Read => BufferState before (load_bytes before addr 8)
  | Write =>
      BufferState (store_bytes before addr 8 (wrap S64 (buffer_word st))) (buffer_word st)
  end.

Definition move_all base st ms := fold_left (move_at base) ms st.

Definition moved_memory base memory ms :=
  buffer_mem (move_all base (BufferState memory 0) ms).

Lemma move_metadata base st m :
  m_regions (buffer_mem (move_at base st m)) = m_regions (buffer_mem st) /\
  m_aux (buffer_mem (move_at base st m)) = m_aux (buffer_mem st).
Proof. now destruct m as [[] d]. Qed.

Theorem moved_metadata base st ms :
  m_regions (buffer_mem (move_all base st ms)) = m_regions (buffer_mem st) /\
  m_aux (buffer_mem (move_all base st ms)) = m_aux (buffer_mem st).
Proof.
  unfold move_all. revert st. induction ms as [|m ms IH]; intro st; [now split|].
  cbn [fold_left]. destruct (IH (move_at base st m)) as [Regions Aux].
  rewrite Regions, Aux. apply move_metadata.
Qed.

Definition span_allowed memory p n :=
  objects_fit (m_regions memory) /\
  access_res memory (ptr_addr p) (ptr_cap p) n Write 1 = Some ok.

Lemma allowed_bounds memory p n :
  span_allowed memory p n ->
  0 <= ptr_addr p /\ ptr_addr p + n <= 2 ^ 48.
Proof.
  intros [Fit Grant].
  unfold access_res, cap_access_res in Grant.
  destruct (ptr_cap p) as [|base|base| |]; try discriminate;
    destruct (object_region base (m_regions memory)) as [obj|] eqn:Here; try discriminate;
    destruct ((_ <=? _) && (_ <=? _)) eqn:Inside; try discriminate.
  rewrite andb_true_iff, !Z.leb_le in Inside.
  specialize (Fit _ _ Here). lia.
Qed.

Lemma move_permitted memory p n m :
  span_allowed memory p n -> fits_move n m ->
  raw_address (ptr_addr p) (displacement m) = ptr_addr p + displacement m /\
  access_res memory (ptr_addr p + displacement m) (ptr_cap p) 8 (direction m) 1 = Some ok.
Proof.
  intros Allowed [Lo Hi]. pose proof (allowed_bounds _ _ _ Allowed) as Bounds.
  destruct Allowed as [Fit Grant].
  assert (Zero : raw_address (ptr_addr p) 0 = ptr_addr p).
  { unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. lia. }
  assert (Offset : raw_address (ptr_addr p) (displacement m) = ptr_addr p + displacement m).
  { unfold raw_address. apply Z.mod_small. lia. }
  split; [exact Offset|]. rewrite <- Offset.
  apply (cap_access_covered (ptr_cap p) (m_regions memory) (ptr_addr p) 0 n Write 1
    (displacement m) 8 (direction m) 1 Fit).
  - rewrite Zero, Z.sub_0_r. exact Grant.
  - lia.
  - lia.
  - lia.
  - lia.
  - reflexivity.
  - apply Z.mod_1_r.
  - now destruct (direction m).
Qed.

Lemma move_preserves_span st p n m :
  span_allowed (buffer_mem st) p n ->
  span_allowed (buffer_mem (move_at (ptr_addr p) st m)) p n.
Proof. now destruct m as [[] d]. Qed.

(** ## The interpreter

    We start with the actual call frame and the compiled
    function's IR body. The only block consumes one unit
    of interpreter fuel when execution enters it. *)

Definition move_env n s d ms := mkGenv (move_module n s d ms) [] InterpRuntime.free.

Definition move_run n s d ms memory p memory' result :=
  exists fr t,
    call_frame (move_function n s d ms) [WPtr p] = Some fr /\
    reachable (move_env n s d ms) (mkConfig fr [] memory 1) t /\
    c_mem t = memory' /\ Semantics.step (move_env n s d ms) t = Done result.

Definition move_config f e memory ins :=
  mkConfig (mkFrame f e [] None (Exec (TAtom "entry") ins JRetVoid)) [] memory 0.

Definition with_span p := put (TAtom "span") (WPtr p) (arguments_of_byte p).
Definition with_value p x := put (TAtom "y") (WInt x) (with_span p).
Definition active_move f p st ms :=
  move_config f (with_value p (buffer_word st)) (buffer_mem st) (map word_move ms).

Lemma move_enter n s d ms memory p memory' result :
  let f := move_function n s d ms in
  move_run n s d ms memory p memory' result <->
  returns_from (move_env n s d ms)
    (move_config f (arguments_of_byte p) memory (move_insts n s d ms)) memory' result.
Proof.
  intro f.
  set (fr := mkFrame f (arguments_of_byte p) [] None (Enter (TAtom "entry") None)).
  assert (Empty : local_objects f = []).
  { unfold f, local_objects. cbn [move_function move_insts fn_blocks b_insts flat_map app].
    rewrite moves_flat_nil by (intros [[] z]; reflexivity). reflexivity. }
  assert (Frame : call_frame f [WPtr p] = Some fr).
  { unfold call_frame. rewrite Empty. unfold f. rewrite move_fixed. reflexivity. }
  rewrite <- (returns_after _ (mkConfig fr [] memory 1) _ _ _ (eq_refl
    (Next (move_config f (arguments_of_byte p) memory (move_insts n s d ms))))).
  unfold move_run. fold f. rewrite Frame.
  split.
  - intros (other & t & Found & Run). injection Found as <-. now exists t.
  - intros (t & Run). exists fr,t. now split.
Qed.

Definition before_moves f memory p ms :=
  move_config f (with_span p) memory (Touch (TAtom "span") :: map word_move ms).

Lemma move_decision ge f n s d ms memory p :
  step ge (move_config f (arguments_of_byte p) memory (move_insts n s d ms)) =
  match access_res memory (raw_address (ptr_addr p) 0) (ptr_cap p) n Write 1 with
  | Some (RVal _) => Next (before_moves f memory p (moves s d ms))
  | Some (RTrap why) => Done (Trap why)
  | Some (RUnchecked why) => Done (Unchecked why)
  | None => Stuck "instruction"
  end.
Proof.
  cbn -[access_res raw_address Z.sub].
  rewrite Z.sub_0_r. destruct (access_res _ _ _ _ _ _) as [[[]|why|why]|]; reflexivity.
Qed.

Lemma move_one ge f n st p m ms :
  span_allowed (buffer_mem st) p n -> fits_move n m ->
  step ge (active_move f p st (m :: ms)) =
    Next (active_move f p (move_at (ptr_addr p) st m) ms).
Proof.
  intros Allowed Good.
  destruct (move_permitted _ _ _ _ Allowed Good) as [Offset Permit].
  destruct m as [[] d]; cbn [displacement direction] in Offset, Permit.
  all: cbn -[access_res raw_address load_bytes store_bytes Z.modulo wrap]; rewrite Offset.
  - unfold int_load_res. now rewrite Permit.
  - now rewrite Permit.
Qed.

Lemma first_move ge f n memory p s ms :
  span_allowed memory p n -> fits_move n (Move Read s) ->
  step ge (move_config f (with_span p) memory (map word_move (Move Read s :: ms))) =
    Next (active_move f p (move_at (ptr_addr p) (BufferState memory 0) (Move Read s)) ms).
Proof.
  intros Allowed Good.
  destruct (move_permitted _ _ _ _ Allowed Good) as [Offset Permit].
  cbn [displacement direction] in Offset, Permit.
  cbn -[access_res raw_address load_bytes Z.modulo]. unfold int_load_res. now rewrite Offset, Permit.
Qed.

(** ## The outcome

    The interpreter returns normally after it executes
    every move. We can characterize all its terminating
    executions by induction on the list. If the check
    traps, it has changed no bytes. *)

Lemma finish_moves ge f n st p ms memory' result :
  span_allowed (buffer_mem st) p n -> Forall (fits_move n) ms ->
  (returns_from ge (active_move f p st ms) memory' result <->
     memory' = buffer_mem (move_all (ptr_addr p) st ms) /\ result = RetVoid).
Proof.
  intros Allowed Good. revert st Allowed.
  induction Good as [|m ms Fit Good IH]; intros st Allowed.
  - apply returns_now. reflexivity.
  - rewrite (returns_after _ _ _ _ _ (move_one ge f n st p m ms Allowed Fit)).
    apply IH. now apply move_preserves_span.
Qed.

Theorem successful_moves n s d ms memory p memory' result :
  valid (move_module n s d ms) = Some true -> span_allowed memory p n ->
  (move_run n s d ms memory p memory' result <->
    memory' = moved_memory (ptr_addr p) memory (moves s d ms) /\ result = RetVoid).
Proof.
  intros Valid Allowed. apply moves_valid_iff in Valid.
  pose proof (allowed_bounds _ _ _ Allowed) as Limits.
  pose proof (Forall_inv Valid) as Fit. pose proof (Forall_inv_tail Valid) as Rest.
  set (ge := move_env n s d ms). set (f := move_function n s d ms).
  assert (Check : step ge (move_config f (arguments_of_byte p) memory (move_insts n s d ms)) =
                  Next (before_moves f memory p (moves s d ms))).
  { rewrite move_decision.
    assert (Zero : raw_address (ptr_addr p) 0 = ptr_addr p).
    { unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. unfold fits_move in Fit. lia. }
    now rewrite Zero, (proj2 Allowed). }
  assert (TouchStep : step ge (before_moves f memory p (moves s d ms)) =
    Next (move_config f (with_span p) memory (map word_move (moves s d ms)))) by reflexivity.
  rewrite move_enter. fold ge f.
  rewrite (returns_after _ _ _ _ _ Check), (returns_after _ _ _ _ _ TouchStep).
  unfold moves. rewrite (returns_after _ _ _ _ _
    (first_move ge f n memory p s (Move Write d :: ms) Allowed Fit)).
  exact (finish_moves ge f n (move_at (ptr_addr p) (BufferState memory 0) (Move Read s))
    p (Move Write d :: ms) memory' result Allowed Rest).
Qed.

Theorem trapped_moves n s d ms memory p memory' result why :
  0 <= ptr_addr p < 2 ^ 64 ->
  access_res memory (ptr_addr p) (ptr_cap p) n Write 1 = Some (RTrap why) ->
  (move_run n s d ms memory p memory' result <-> memory' = memory /\ result = Trap why).
Proof.
  intros Range Denied. rewrite move_enter. apply returns_now.
  rewrite move_decision. unfold raw_address.
  now rewrite Z.add_0_r, (Z.mod_small _ _ Range), Denied.
Qed.
