(** A single [[check]] can authorize several accesses. The first
    instruction uses the start of the checked span. Later ones
    can use other offsets. We compare the first pair of IR steps
    with the fused code for any span that the backend can emit.

    We follow the common branch before the access. The proof of
    the access itself then starts with both pointer words in
    registers and the operand bytes ready to read or write. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate Coverage.
From Backend Require Fuse.
From Backend Require Import Text Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Frame Amd64Checks Amd64Flight Amd64Access Amd64Flow
  Amd64IR Amd64Pair Amd64FailAccess Amd64PointerCheck.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** Fusion accepts an access at the start of the checked span. The
    span may cover additional bytes and require stronger alignment. *)
Lemma fuse_check_access side p q earlier n rights al raw ac rest :
  supported_check n al ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  Fuse.access_offset ac = 0 ->
  Fuse.fused_inst (aligned_test p q earlier side n rights al) (raw :: rest) =
    Some (FFused (aligned_check side n rights al) ac,true).
Proof.
  intros [Range Align] Select Zero.
  assert (Size : (0 <? n) && (n <=? 2147483647) = true).
  { rewrite andb_true_iff, Z.ltb_lt, Z.leb_le. lia. }
  destruct side; cbn [Fuse.fused_inst aligned_test aligned_check Fuse.emitted_check];
    rewrite Select, Zero, Size; destruct Align as [-> | [-> | [-> | ->]]]; reflexivity.
Qed.

(** The smaller operand uses no additional permissions. Its
    alignment divides the alignment tested by the check, so the
    address is also aligned for the operand. *)
Lemma access_in_span m a c n rights al size need align :
  size <= n -> Validate.rights_allow rights need = true ->
  0 < align -> al mod align = 0 ->
  access_res m a c n rights al = Some ok ->
  access_res m a c size need align = Some ok.
Proof.
  intros Size Allow Positive Div Pass.
  assert (Aligned : aligned_res a align = ok).
  { apply Coverage.aligned_res_ok.
    exact (Coverage.aligned_divisor a al align Positive
             (access_aligned _ _ _ _ _ _ Pass) Div). }
  unfold access_res, cap_access_res in *.
  destruct c as [|base|base|f|name|token|]; try discriminate;
    destruct (object_region base (m_regions m)) as [r|]; try discriminate;
    destruct ((addr base <=? a) && (a + n <=? r_end r)) eqn:Bounds; try discriminate;
    rewrite andb_true_iff, !Z.leb_le in Bounds;
    replace ((addr base <=? a) && (a + size <=? r_end r)) with true
      by (symmetry; rewrite andb_true_iff, !Z.leb_le; lia).
  - now rewrite Aligned.
  - destruct rights, need; try discriminate; cbn [readonly_access_res]; now rewrite Aligned.
Qed.

(** The branch on failure skips even the local labels of a
    pointer protocol. On success we concatenate the execution of
    the check with the access, preserving its exact call trace. *)
Lemma covering_pair_after_selection ge cfg b rest j e m p q earlier side raw rt hs cx s
    prefix lines a base c z n rights al out m' (post : machine -> calls -> Prop) :
  let first := aligned_test p q earlier side n rights al in
  let failure := failure_label_aligned cx n rights al in
  supported_check n al -> Z.of_nat (size_bytes z) <= n ->
  test_inputs e p earlier side a c ->
  raw_address a 0 = a -> prior_access side m a c n ->
  span_run cx s m prefix a base c n rights al hs ->
  avoids failure prefix = true -> avoids failure lines = true ->
  (access_res m a c n rights al = Some ok ->
    step ge (at_code cfg b (raw :: rest) j (put q (WPtr (mkPtr a c)) e) m) =
      Next (at_code cfg b rest j out m') /\
    forall u, scratch_only s u -> bytes u = bytes s -> get_reg S64 RAX u = a ->
      get_reg S64 RCX u = base -> ready cx u m a z ->
      exists t trace, run_flow rt (advance hs prefix) lines u =
        Some (None,t,trace) /\ post t trace) ->
  agree (access_res m a c n rights al)
    (two_steps ge (at_code cfg b (first :: raw :: rest) j e m))
    (run_flow rt hs (prefix ++ lines) s) s failure (at_code cfg b rest j out m') post.
Proof.
  intros first failure N Size Env W Prior [u [S [B [A [C Prefix]]]]] Skip Rest Good.
  unfold first.
  destruct (access_res m a c n rights al) as [[[]|why|why]|] eqn:Access; try contradiction;
    rewrite (checked_steps ge cfg b rest j e m p q earlier side a c n _ al _ _ Env W
               (proj1 (proj1 N)) Prior Access).
  - destruct Prefix as [Prefix Ready]. destruct (Good eq_refl) as [IR Go].
    destruct (Go u S B A C (Ready z Size)) as [t [trace [Run Result]]].
    split; [exact IR|]. exists t, trace. split; [|exact Result].
    exact (flow_continue rt hs prefix _ s u t [] trace None
             (checked_flow _ _ _ _ _ Prefix) Run).
  - split; [reflexivity|]. exists u. split; [|exact (conj B S)].
    eapply flow_exit.
    + apply checked_exit; [exact Prefix|exact Skip].
    + exact Rest.
Qed.

(** The stack emitter loads both words of the checked pointer from
    the frame. The following instruction uses that address directly. *)
Lemma covering_pair ge cfg b rest j e m p q earlier side raw ac rt hs cx i s
    a base c z n rights al out m' (post : machine -> calls -> Prop) :
  let first := aligned_test p q earlier side n rights al in
  let prefix := prefix_lines_aligned cx p side n rights al in
  supported_check n al -> Z.of_nat (size_bytes z) <= n ->
  test_inputs e p earlier side a c ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  pointer_slot cx s p a base -> heap_operand cx s m a n base c side ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  Fuse.access_offset ac = 0 -> access_place ac = AtValue (Tmp p) ->
  (access_res m a c n rights al = Some ok ->
    step ge (at_code cfg b (raw :: rest) j (put q (WPtr (mkPtr a c)) e) m) =
      Next (at_code cfg b rest j out m') /\
    forall u, scratch_only s u -> bytes u = bytes s -> get_reg S64 RAX u = a ->
      get_reg S64 RCX u = base -> ready cx u m a z ->
      exists t trace, run_flow rt (advance hs prefix) (raw_access cx b (decimal i) ac) u =
        Some (None,t,trace) /\ post t trace) ->
  pair_agrees ge cfg b rest j e m first raw rt hs cx i s
    (access_res m a c n rights al) (failure_label_aligned cx n rights al) out m' post.
Proof.
  intros first prefix N Size Env L E F Ptr Obj Select Zero Place Good single proofs.
  unfold emitted_pair, first.
  rewrite select_check, (fuse_check_access side p q earlier n rights al raw ac rest
                          N Select Zero), (access_lines _ _ _ _ _ _ _ _ _ Place).
  exact (covering_pair_after_selection ge cfg b rest j e m p q earlier side raw rt hs cx s
           prefix _ a base c z n rights al out m' post N Size Env
           (slot_address_exact _ _ _ _ _ Ptr) (operand_prior _ _ _ _ _ _ _ _ Obj)
           (checked_span cx s m p a base c side n rights al hs N L E F Ptr Obj)
           (avoids_prefix _ _ _ _ _ _ _ N) (avoids_raw_access _ _ _ _ _ _ _) Good).
Qed.
