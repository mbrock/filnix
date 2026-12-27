(** The [[check]] before an integer [[cas|compare-and-exchange]]
    must allow writes, even when the expected value differs from
    the old one. A failed check jumps past the operand loads as
    well as the exchange. A successful check lets us compare the
    two IR steps with the allocator's code for the fused access.

    The checked address lies outside the frame. The conditional
    write therefore leaves the live slots alone, and saving the
    old value to a slot cannot change the object. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse.
From Backend Require Import Text Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Checks Amd64Access Amd64Flow Amd64IR Amd64Covering
  Amd64ReusedCheck Amd64AllocatedHome Amd64AllocatedCheck Amd64AllocatedLoad
  Amd64AllocatedPair Amd64Guarded Amd64CmpXchgIR Amd64CmpXchg Amd64CmpXchgAllocated.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The object and the result

    We describe the two possible writes in program order. The heap
    write leaves the frame intact, and the result move preserves
    every byte outside the frame. *)

Local Lemma heap_keeps_homes rc s live e z a hit nv :
  slots_laid_out (rc_cx rc) ->
  (a + Z.of_nat (size_bytes z) <= regs s RBP - cx_size (rc_cx rc) \/ regs s RBP <= a) ->
  allocated_represents rc live e s ->
  allocated_represents rc live e (set_bytes (cas_bytes_after z (bytes s) a hit nv) s).
Proof.
  intros L Apart Rep n v Live Lookup.
  eapply (allocated_word_preserved rc s); [exact L|reflexivity|intros; reflexivity| |exact (Rep n v Live Lookup)].
  intros i In. destruct hit; [apply write_bytes_outside; lia|reflexivity].
Qed.

Lemma home_written_outside rc s u d l val :
  slots_laid_out (rc_cx rc) -> home_written rc s u d l val ->
  forall x, x < regs s RBP - cx_size (rc_cx rc) \/ regs s RBP <= x ->
    bytes u x = bytes s x.
Proof.
  intros L [D _ B _ _] x X. rewrite B.
  pose proof (home_cases _ _ _ D) as H. destruct l as [|off|]; try reflexivity.
  destruct (L _ _ (proj2 H)) as [Range _].
  apply write_bytes_outside. unfold slot_address. cbn. lia.
Qed.

(** At the target we can state the new bit pattern even when the
    comparison fails. Everywhere outside the frame, any byte that
    agreed with the IR before the exchange still agrees afterwards. *)
Local Lemma cas_heap_result rc s u d l val z m a hit nv :
  slots_laid_out (rc_cx rc) ->
  (a + Z.of_nat (size_bytes z) <= regs s RBP - cx_size (rc_cx rc) \/ regs s RBP <= a) ->
  home_written rc (set_bytes (cas_bytes_after z (bytes s) a hit nv) s) u d l val ->
  read_at z (bytes u) a = (if hit then wrap z nv else read_at z (bytes s) a) /\
  forall x, x < regs s RBP - cx_size (rc_cx rc) \/ regs s RBP <= x ->
    bytes s x = m_bytes m x ->
    bytes u x = m_bytes (if hit then store_bytes m a (Z.of_nat (size_bytes z)) nv else m) x.
Proof.
  intros L Apart Home.
  pose proof (home_written_outside _ _ _ _ _ _ L Home) as Outside.
  cbn [set_bytes regs bytes] in Outside. split.
  - transitivity (read_at z (cas_bytes_after z (bytes s) a hit nv) a).
    + apply read_at_agree. intros i In. apply Outside. lia.
    + destruct hit; [|reflexivity]. unfold cas_bytes_after.
      now rewrite read_write_at_same, wrap_wrap.
  - intros x X Same. rewrite Outside by assumption. destruct hit; [|exact Same].
    unfold cas_bytes_after. rewrite write_at_wrap, <- write_at_store_bytes.
    unfold write_at, write_bytes. now rewrite Same.
Qed.

(** ## The checked exchange

    The successful path needs a home for the result and values
    for both operands. The check can cover a larger span with
    stronger alignment than the exchange itself requires. *)

Definition cas_observation rc live s m d l z a nv old (hit : bool) val out m' u (trace : calls) :=
  let cx := rc_cx rc in
  let data := cas_bytes_after z (bytes s) a hit nv in
  trace = [] /\ flags u ZF = hit /\ mapped u = mapped s /\
  home_written rc (set_bytes data s) u d l val /\
  allocated_represents rc (allocated_after rc live d) out u /\
  read_at z (bytes u) a = (if hit then wrap z nv else old) /\
  (forall x, x < regs s RBP - cx_size cx \/ regs s RBP <= x ->
     bytes s x = m_bytes m x -> bytes u x = m_bytes m' x) /\
  forall g, g <> RAX -> g <> RCX -> g <> RDX -> outside_register g l -> regs u g = regs s g.

Lemma cas_in_span t k z n rights al :
  let size := Z.of_nat (size_bytes z) in
  integer_cas t k = Some z -> covers_operand (Validate.XCas t) Write n rights al ->
  size <= n /\ forall m a c, access_res m a c n rights al = Some ok ->
    access_res m a c size Write size = Some ok.
Proof.
  intros size Width Cover.
  change (cas_bytes t <= n /\ Validate.rights_allow rights Write = true /\
    al mod cas_bytes t = 0) in Cover.
  rewrite <- (proj1 (cas_size _ _ _ Width)) in Cover.
  destruct Cover as [Size [Allow Div]].
  split; [exact Size|]. intros m a c.
  exact (access_in_span m a c n rights al size Write size Size Allow
           ltac:(destruct z; reflexivity) Div).
Qed.

(** The check may have reloaded the pointer or computed its
    address from an index. The exchange needs the same registers
    and the same mapping after either sequence. *)
Lemma cas_success ge cfg b rest j e m q d rt hs rc s a base c live l t k z expect new ev nv :
  let cx := rc_cx rc in
  let size := Z.of_nat (size_bytes z) in
  integer_cas t k = Some z ->
  raw_address a 0 = a -> access_res m a c size Write size = Some ok ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  let e' := put q (WPtr (mkPtr a c)) e in
  (allocated_represents rc live e s /\ operand_live live expect /\ operand_live live new /\
    value_x ge e' k expect = Some (WInt ev) /\ value_x ge e' k new = Some (WInt nv) /\
    key_pm_loc rc (KTmp d) = Some l /\ (temp_is_w rc d = true -> k = W)) ->
  let old := load_bytes m a size in
  let hit := old =? wrap z ev in
  let val := cas_value t k old in
  let out := put d (WInt val) e' in
  let m' := if hit then store_bytes m a size nv else m in
  step ge (at_code cfg b (Let d k (RawCas t 0) [Tmp q; expect; new] :: rest) j e' m) =
    Next (at_code cfg b rest j out m') /\
  forall u, scratch_only s u -> bytes u = bytes s -> get_reg S64 RAX u = a ->
    get_reg S64 RCX u = base -> ready cx u m a z ->
    exists v trace, run_flow rt hs (rraw_cas rc t k d expect new) u =
      Some (None,v,trace) /\
      cas_observation rc live s m d l z a nv old hit val out m' v trace.
Proof.
  intros cx size Width Exact Pass L E F e' [Rep [X [Y [V [New [D Class]]]]]] old hit val out m'.
  set (data := cas_bytes_after z (bytes s) a hit nv).
  split.
  - exact (cas_step ge cfg b rest j e' m q a c d k t expect new _ _ _ _
      Exact
      ltac:(unfold e'; now rewrite lookup_put_name, term_eqb_refl)
      V New (integer_cas_ok _ _ _ _ _ _ _ _ Width Pass)).
  - intros u S B A _ [Acc [Apart Addr]].
    assert (BP : regs u RBP = regs s RBP) by (apply (proj2 S); discriminate).
    pose proof (frame_placed_preserved _ s u F BP (proj1 S)) as Placed.
    pose proof (allocated_represents_checked _ _ _ _ q a c Rep) as Checked.
    pose proof (allocated_prefix_preserves _ _ _ _ _ L S B Checked) as Frame.
    rewrite <- A in Acc.
    destruct (allocated_raw_cas rt hs
      rc ge live e' d l t k z expect new ev nv u Width L E Placed Frame X Y V New D Class Acc)
      as [v [Run [Home [Flag [Map Other]]]]].
    rewrite A, Addr in Home, Flag. rewrite B in Home, Addr. rewrite BP in Apart.
    assert (WriteHome : home_written rc (set_bytes data s) v d l val).
    { exact (home_written_after_prefix rc (set_bytes data s) (set_bytes data u) v
               d l val S eq_refl Home). }
    destruct (cas_heap_result _ _ _ _ _ _ z m a hit nv L Apart WriteHome) as [Read Bytes].
    exists v, []. split; [exact Run|]. split; [reflexivity|]. split; [exact Flag|].
    split; [now rewrite Map, (proj1 S)|]. split; [exact WriteHome|]. split.
    + eapply home_written_represents; [exact L|exact WriteHome|].
      exact (heap_keeps_homes _ _ _ _ _ _ _ _ L Apart Checked).
    + rewrite Addr in Read. split; [exact Read|]. split; [exact Bytes|].
      intros. now rewrite Other, (proj2 S) by assumption.
Qed.

Theorem allocated_cas_pair ge cfg b rest j e m p q earlier side d rt hs rc i s
    a base c live l t k z expect new ev nv n rights al :
  let cx := rc_cx rc in
  let size := Z.of_nat (size_bytes z) in
  integer_cas t k = Some z ->
  supported_check n al -> covers_operand (Validate.XCas t) Write n rights al ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_pointer rc s p a base -> heap_operand cx s m a n base c side ->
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
  allocated_pair_agrees ge cfg b rest j e m (aligned_test p q earlier side n rights al)
    (Let d k (RawCas t 0) [Tmp q; expect; new]) rt hs rc i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al) out m'
    (cas_observation rc live s m d l z a nv old hit val out m').
Proof.
  intros cx size Width N Cover Env L E F Ptr Heap e' Valid old hit val out m'.
  destruct (cas_in_span _ _ _ _ _ _ Width Cover) as [Size Pass].
  refine (allocated_pair ge cfg b rest j e m p q earlier side _
    (ACas d k t 0 (AtValue (Tmp p)) expect new) rt hs rc i s a base c z n rights al
    _ _ _ N Size Env L E F Ptr Heap _ eq_refl eq_refl _ _).
  - cbn [Fuse.proven_access]. unfold name_eqb. rewrite term_eqb_refl. destruct k; reflexivity.
  - apply (skips_access _ _ _ p); [exact N|reflexivity].
  - intro Access.
    exact (cas_success ge cfg b rest j e m q d rt (advance hs (allocated_prefix rc p side n rights al))
      rc s a base c live l t k z expect new ev nv Width (allocated_address_exact _ _ _ _ _ Ptr)
      (Pass _ _ _ Access) L E F (Valid Access)).
Qed.
