(** The register allocator can combine a pointer calculation
    with a [[check]] and an integer [[cas|compare-and-exchange]].
    The calculation may copy the pointer or add or subtract an
    offset. The emitted code keeps the resulting address in
    [%rax] until the exchange needs the register for its expected
    value.

    We start at two different points in the source. Starting at
    the pointer calculation lets us compare all three IR steps.
    Starting at the check lets us use the address the interpreter
    has already computed, even when the machine still has to
    compute it from the original operands. *)

From Stdlib Require Import ZArith List Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Text Asm Plan Layout Regs EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Checks Amd64Access Amd64Flow Amd64IR Amd64Pair
  Amd64Covering Amd64ReusedCheck Amd64AllocatedHome Amd64FlightAdd Amd64FlightIndex
  Amd64FlightSub Amd64FlightPair Amd64Guarded Amd64FlightGuard Amd64CmpXchg Amd64CmpXchgPair.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Three source instructions

    A single use lets the allocator omit the intermediate address.
    Both integer operands still have to be available after computing
    that address. The calculation changes only scratch registers. *)

Theorem flight_form_cas_correct ge cfg b rest j e m p d form delta q dst rt hs rc reads i s
    a base c live l t k z expect new ev nv n rights al :
  let cx := rc_cx rc in
  let size := Z.of_nat (size_bytes z) in
  let addr := raw_address a (form_delta form delta) in
  let ptr := WPtr (mkPtr addr c) in
  let e' := put q ptr (put d ptr e) in
  single_flight_use reads d -> integer_cas t k = Some z ->
  supported_check n al -> covers_operand (Validate.XCas t) Write n rights al ->
  lookup p e = Some (WPtr (mkPtr a c)) -> flight_offset rc s e (form_offset form) delta ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m addr n base c None ->
  (access_res m addr c n rights al = Some ok ->
    allocated_represents rc live e s /\ operand_live live expect /\ operand_live live new /\
    value_x ge e' k expect = Some (WInt ev) /\ value_x ge e' k new = Some (WInt nv) /\
    key_pm_loc rc (KTmp dst) = Some l /\ (temp_is_w rc dst = true -> k = W)) ->
  let old := load_bytes m addr size in
  let hit := old =? wrap z ev in
  let val := cas_value t k old in
  let out := put dst (WInt val) e' in
  let m' := if hit then store_bytes m addr size nv else m in
  flight_agrees ge cfg b rest j e m (form_flight p d form) (flight_test d q n rights al)
    (Let dst k (RawCas t 0) [Tmp q; expect; new]) rt hs rc reads i s
    (access_res m addr c n rights al) (failure_label_aligned cx n rights al) out m'
    (cas_observation rc live s m dst l z addr nv old hit val out m').
Proof.
  intros cx size addr ptr e' Once Width N Cover Env Index L E F Ptr Obj Valid old hit val out m'.
  destruct (cas_in_span _ _ _ _ _ _ Width Cover) as [Size Pass].
  refine (flight_form_pair ge cfg b rest j e m p d form delta q _
    (ACas dst k t 0 (AtValue (Tmp d)) expect new) rt hs rc reads i s a base c z n rights al
    _ _ _ Once N Size Env Index L E F Ptr Obj _ eq_refl eq_refl _ _ _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. destruct k; reflexivity.
  - destruct t; try discriminate Width; reflexivity.
  - apply (skips_access _ _ _ d); [exact N|reflexivity].
  - intro Access. destruct (Valid Access) as [Rep Inputs].
    exact (cas_success ge cfg b rest j (put d ptr e) m q dst rt (form_flags hs rc p form n rights al)
      rc s addr base c live l t k z expect new ev nv Width (flight_add_exact a (form_delta form delta))
      (Pass _ _ _ Access) L E F (conj (allocated_represents_checked _ _ _ _ d addr c Rep) Inputs)).
Qed.

(** ## Starting at the check in the IR

    The machine first produces the address and lower bound in
    registers. The following result uses only that effect of
    the setup, so a caller can supply either a separate reload
    or a combined calculation. *)

Theorem setup_cas_correct ge cfg b rest j e m p q earlier side d rt hs rc setup s
    a base c live l t k z expect new ev nv n rights al :
  let cx := rc_cx rc in
  let size := Z.of_nat (size_bytes z) in
  let test := aligned_test p q earlier side n rights al in
  let raw := Let d k (RawCas t 0) [Tmp q; expect; new] in
  let lines := (setup ++ guard_lines cx side n rights al) ++ rraw_cas rc t k d expect new in
  integer_cas t k = Some z ->
  supported_check n al -> covers_operand (Validate.XCas t) Write n rights al ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  setup_run rt hs setup s a base -> heap_operand cx s m a n base c side ->
  let e' := put q (WPtr (mkPtr a c)) e in
  (access_res m a c n rights al = Some ok ->
    allocated_represents rc live e s /\ operand_live live expect /\ operand_live live new /\
    value_x ge e' k expect = Some (WInt ev) /\ value_x ge e' k new = Some (WInt nv) /\
    key_pm_loc rc (KTmp d) = Some l /\ (temp_is_w rc d = true -> k = W)) ->
  let old := load_bytes m a size in
  let hit := old =? wrap z ev in
  let val := cas_value t k old in
  let out := put d (WInt val) e' in
  let m' := if hit then store_bytes m a size nv else m in
  agree (access_res m a c n rights al)
    (two_steps ge (at_code cfg b (test :: raw :: rest) j e m))
    (run_flow rt hs lines s) s (failure_label_aligned cx n rights al)
    (at_code cfg b rest j out m') (cas_observation rc live s m d l z a nv old hit val out m').
Proof.
  intros cx size test raw lines Width N Cover Env L E F [u [Go [A [C [B Keep]]]]] Obj
    e' Valid old hit val out m'.
  destruct (cas_in_span _ _ _ _ _ _ Width Cover) as [Size Pass].
  assert (Exact : raw_address a 0 = a).
  { rewrite <- A. unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small, get_reg_range. }
  set (guard := guard_lines cx side n rights al).
  assert (Span : span_run cx u m guard a base c n rights al (advance hs setup)).
  { eapply (checked_span_after_load cx u m [] a base c side n rights al _ N).
    - exact (heap_operand_kept _ _ _ _ _ _ _ _ _ Keep B Obj).
    - exists u. repeat split; try assumption. }
  unfold lines. rewrite <- app_assoc.
  refine (Amd64FlightPair.agree_after_calculation _ _ _ _ _ _ _ _ _ _ _ Go B Keep _).
  refine (covering_pair_after_selection ge cfg b rest j e m p q earlier side raw rt
    (advance hs setup) cx u guard _ a base c z n rights al out m' _
    N Size Env Exact (operand_prior _ _ _ _ _ _ _ _ Obj) Span _ _ _).
  - destruct N as [_ Align].
    destruct Align as [-> | [-> | [-> | ->]]], side as [[]|], rights; reflexivity.
  - exact (skips_access rc b (decimal 0) p (ACas d k t 0 (AtValue (Tmp p)) expect new)
      n rights al N eq_refl).
  - intro Access.
    destruct (cas_success ge cfg b rest j e m q d rt (advance (advance hs setup) guard)
      rc s a base c live l t k z expect new ev nv Width Exact (Pass _ _ _ Access)
      L E F (Valid Access)) as [IR GoRaw].
    split; [exact IR|]. intros v Other Bytes.
    exact (GoRaw v (scratch_trans _ _ _ Keep Other) (eq_trans Bytes B)).
Qed.
