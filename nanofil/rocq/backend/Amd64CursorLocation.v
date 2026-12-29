(** We connect the two words of the caller's pointer to
    the earlier [[check]] named by the IR. The checker
    must justify the recorded span when the machine
    reaches the address setup for the new access. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Checks Amd64Guarded Amd64Flow
  Amd64Procedure Amd64LoopAttempt Amd64LoopOperand Amd64NativeHeap
  Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReusePolicy Amd64NativeTransfer
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditSpans
  Amd64AuditCheck Amd64AuditInterface Amd64Location Amd64LocationChoice
  Amd64LocationAgreement Amd64LocationSetup Amd64CursorPermission Amd64CursorTransfer
  Amd64ReusePosition Amd64StaticUsesMap Amd64ScalarMove.
From Backend Require Fuse Emit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The check recorded at the setup

    A location hint records the distance from an input
    register to the address of a temporary. We add the
    lower offset of the [[live-fact|live fact]] to get
    the first byte of the original check. *)

Definition cursor_origin h lo :=
  let c := hint_words h in
  Origin (hint_input c) (hint_delta c + lo).

Definition span_claim h lo hi r al :=
  Span (hint_root (hint_words h)) (cursor_origin h lo) (hi-lo) r al.

Definition span_known cs h (s : cursor_span) :=
  let '(lo,hi,r) := s in knows cs (span_claim h lo hi r 1).

Definition cursor_claims k h fa extra :=
  knows (claims k) (span_claim h (f_lo fa) (f_hi fa) (f_r fa) (f_al fa)) &&
  forallb (span_known (claims k) h) extra.

Definition claims_at table pc h fa extra :=
  match nth_error table pc with
  | Some (Some k) => cursor_claims k h fa extra
  | _ => false
  end.

Definition proposed_pointer w h :=
  mkPtr (proposed_address w h) (authority w (hint_root (hint_words h))).

Lemma cursor_origin_address w h lo :
  word_of (initial w) (cursor_origin h lo) =
  raw_address (proposed_address w h) lo.
Proof.
  unfold cursor_origin, proposed_address. cbv zeta.
  rewrite (input_shift _ _ (hint_delta (hint_words h))).
  rewrite Z.add_simpl_l. reflexivity.
Qed.

Lemma cursor_claim_test a w k v h lo hi r al :
  holds_all a w k v ->
  knows (claims k) (span_claim h lo hi r al) = true ->
  cursor_test (objects w) (proposed_pointer w h) lo hi r al = true.
Proof.
  intros (_ & _ & _ & Cs) Known.
  apply knows_spec in Known. rewrite Forall_forall in Cs.
  destruct (Cs _ Known) as (_ & _ & _ & _ & Pass).
  rewrite cursor_origin_address in Pass. now apply cursor_test_ok.
Qed.

Lemma cursor_claims_sound a w k v h fa extra :
  holds_all a w k v -> cursor_claims k h fa extra = true ->
  cursor_accepts (objects w) (proposed_pointer w h) fa extra = true.
Proof.
  intros Holds. unfold cursor_claims, cursor_accepts.
  rewrite !andb_true_iff, !forallb_forall.
  intros [First More]. split.
  - exact (cursor_claim_test _ _ _ _ _ _ _ _ _ Holds First).
  - intros [[lo hi] r] InSpans.
    exact (cursor_claim_test a w k v h lo hi r 1 Holds (More _ InSpans)).
Qed.

(** ## Connecting a home to its object

    A caller can pass a null [[capability]]. A successful
    span check excludes that case before we look up the
    header. The proof uses the saved lower word even if
    the current instruction reloads only the address. *)

Local Lemma cursor_root_object a w v base c addr :
  well_placed a w -> intact a w v ->
  native_root (objects w) (read_only w) base c ->
  base <> 0 ->
  cursor_object v (objects w) (mkPtr addr c) (match c with Obj i | Ro i => i | _ => global_id 0 end).
Proof.
  intros Layout Safe Root Nonzero.
  destruct Root as [|base reg Region]; [contradiction|].
  replace (match object_cap base (read_only w base) with Obj i | Ro i => i | _ => global_id 0 end) with base by (unfold object_cap; now destruct (read_only w base)).
  exists reg,(read_only w base).
  split; [reflexivity|]. split; [exact Region|]. split.
  - exact (small_objects _ _ Layout _ _ Region).
  - exact (intact_headers _ _ _ Layout Safe _ _ Region).
Qed.

Theorem measured_cursor f pl rc a w v h k fa extra :
  well_placed a w ->
  measured_pointer f pl rc a w v h ->
  holds_all a w k v -> cursor_claims k h fa extra = true ->
  cursor_represents (ReuseAllocated rc) (hint_name h) v
    (objects w) (proposed_pointer w h) (root_id w (hint_root (hint_words h))) fa extra.
Proof.
  intros Layout Measured Holds Claims.
  assert (RootIn : In (hint_root (hint_words h)) (root_registers a)).
  { destruct Holds as (_ & _ & _ & All). apply andb_true_iff in Claims as [First _]. apply knows_spec in First. rewrite Forall_forall in All. exact (proj1 (All _ First)). }
  split.
  - intros rt. rewrite (root_address _ _ _ Layout RootIn). exact (measured_words rt _ _ _ _ _ _ _ Layout Measured).
  - split; [|exact (cursor_claims_sound _ _ _ _ _ _ _ Holds Claims)].
    destruct Holds as (Safe & _ & _ & All).
    apply andb_true_iff in Claims as [First _]. apply knows_spec in First.
    rewrite Forall_forall in All.
    destruct (All _ First) as [Root [Nonzero _]].
    eapply cursor_root_object; [exact Layout|exact Safe| |exact Nonzero].
    exact (entry_roots _ _ Layout _ Root).
Qed.

(** A checked table supplies both the register assignment
    and the spans before this particular instruction. Its
    control flow proof covers every path to that line. *)
Theorem cursor_at_setup sy f pl rc code table first h fa extra :
  let spec := from_plan pl (rc_cx rc) in
  let a := bounds spec in
  lower_function sy f = Some pl ->
  location_table a code (symbol spec) table ->
  check_hint f pl rc table first h = true ->
  claims_at table first h fa extra = true ->
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall n v, arrives rt hs (symbol spec) code (initial w) n first v ->
    intact a w v /\ In (hint_root (hint_words h)) (root_registers a) /\
    cursor_represents (ReuseAllocated rc) (hint_name h) v
      (objects w) (proposed_pointer w h) (root_id w (hint_root (hint_words h))) fa extra.
Proof.
  intros spec a Lower Rows Hint Claims w rt hs Layout Poll n v Seen.
  destruct (Rows _ _ _ Layout Poll _ _ _ Seen) as (k & Index & Holds).
  unfold claims_at in Claims. rewrite Index in Claims.
  pose proof (checked_measurements _ _ _ _ _ _ _ _ Lower Rows Hint
    w rt hs Layout Poll n v Seen) as Measured.
  split; [exact (proj1 Holds)|]. split.
  - exact (proj1 (proj2 (proj1 Measured))).
  - exact (measured_cursor _ _ _ _ _ _ _ _ _ _ Layout Measured Holds Claims).
Qed.

(** ## The physical operand

    The earlier check authorizes the range of the original
    pointer. The cursor supplies permission for exactly the
    bytes that the machine now tries to read or write. We
    keep the caller's root in the result. *)

Definition cursor_payload a w rt hnd l v root z addr need al :=
  let p := effective_address addr v in
  let width := Z.of_nat (size_bytes z) in
  intact a w v /\
  allowed a w p width need /\
  permitted_transfer rt hnd l v (objects w) (read_only w) (root_word w root)
    (authority w root) z addr need al /\
  forall act t, procedure_step rt hnd l v = Some (act,t) -> intact a w t.

Lemma cursor_effect a w rt hnd l u v root z addr need x pp :
  let p := effective_address addr v in
  let base := root_word w root in
  well_placed a w -> intact a w u -> In root (root_registers a) ->
  ptr_cap pp = authority w root ->
  cursor_object u (objects w) pp (root_id w root) ->
  fst (access_size_align x) = Z.of_nat (size_bytes z) ->
  cursor_grant (objects w) pp (root_id w root) p x need ->
  full_transfer rt hnd l (cursor_pair u base p) v z addr need (snd (access_size_align x)) ->
  cursor_payload a w rt hnd l v root z addr need (snd (access_size_align x)).
Proof.
  intros p base Layout Safe Root Cap (current_reg & current_ro & _ & _ & _ & Header) Width Grant Transfer.
  pose proof Transfer as (_ & _ & B & M & _ & _ & _ & Effect).
  assert (Current : intact a w v).
  { eapply preserves_trans; [exact Safe|]. apply preserves_same; assumption. }
  pose proof (root_address _ _ _ Layout Root) as Eq. fold base in Eq.
  assert (Lower : get_reg S64 RCX (cursor_pair u base p) = base).
  { unfold cursor_pair. rewrite reloaded_lower. rewrite <- Eq; exact (lower_reg _ _ _ _ Header). }
  assert (Permission : allowed a w p (Z.of_nat (size_bytes z)) need).
  { destruct Grant as (Pass & reg & ro & _ & Region & _ & _ & Lo & Hi).
    rewrite <- Width. rewrite Cap in Pass.
    eapply InPayload; [exact Root|exact Region|unfold base in Eq; rewrite <- Eq; exact Lo|exact Hi|exact Pass]. }
  split; [exact Current|]. split; [exact Permission|]. split.
  - exact (transfer_preserves_objects _ _ _ _ _ _ _ _ _ _ _ _ _
      (objects_apart _ _ Layout) (intact_headers _ _ _ Layout Current)
      (entry_roots _ _ Layout _ Root) Lower Transfer).
  - intros act t Step. destruct (Effect _ _ Step) as (_ & _ & [Map Change] & Away & _).
    eapply preserves_trans; [exact Current|].
    destruct Change as [Same|[-> _]].
    + apply preserves_same; congruence.
    + eapply preserves_write; [exact Layout|exact Permission|congruence|].
      intros i Range. rewrite B. exact (Away _ Range).
Qed.

Definition measured_payload a w rt hs code first rc ac h x off need z (n : nat) v :=
  let em := ReuseAllocated rc in
  let pc := (first + reuse_offset em (Tmp (hint_name h)) ac)%nat in
  let addr := mkAddress (payload_register ac) 0 in
  let p := effective_address addr v in
  p = raw_address (proposed_address w h) off /\
  cursor_grant (objects w) (proposed_pointer w h) (root_id w (hint_root (hint_words h))) p x need /\
  exists l, nth_error code pc = Some l /\
    cursor_payload a w rt (hs n pc) l v (hint_root (hint_words h)) z addr need
      (snd (access_size_align x)).

Theorem measured_visit sy f pl rc code table first h fa extra ac x off need z :
  let spec := from_plan pl (rc_cx rc) in
  let a := bounds spec in
  lower_function sy f = Some pl ->
  location_table a code (symbol spec) table ->
  check_hint f pl rc table first h = true ->
  claims_at table first h fa extra = true ->
  fst (access_size_align x) = Z.of_nat (size_bytes z) ->
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall n v,
    cursor_visit rt hs (symbol spec) code (initial w) first (ReuseAllocated rc)
      ac (hint_name h) fa extra x off need z n v ->
    measured_payload a w rt hs code first rc ac h x off need z n v.
Proof.
  intros spec a Lower Rows Hint Claims Width w rt hs Layout Poll n v
    (_ & u & word & l & Seen & _ & Line & Address & More).
  destruct (cursor_at_setup _ _ _ _ _ _ _ _ _ _ Lower Rows Hint Claims
    w rt hs Layout Poll _ _ Seen) as (Safe & Root & Input).
  destruct (More _ _ _ Input) as (-> & Grant & Transfer).
  split; [exact Address|]. split; [exact Grant|].
  rewrite (root_address _ _ _ Layout Root) in Transfer.
  exists l. split; [exact Line|].
  eapply cursor_effect; [exact Layout|exact Safe|exact Root| |exact (proj1 (proj2 Input))
    |exact Width|exact Grant|exact Transfer].
  reflexivity.
Qed.

(** The compiler supplies the position and the actual
    allocation. A table checked on control flow supplies
    the earlier span and both input words. The proof
    makes no assumption that the table has already
    justified the payload instruction itself. *)
Theorem checked_cursor_scalar sy md f pl code ordinal b k raw rest q x off need fa extra
    h rc ac first z table :
  let spec := from_plan pl (rc_cx rc) in
  let a := bounds spec in
  valid md = Some true -> In (IFunc f) md ->
  nth_error (fn_blocks f) ordinal = Some b ->
  skipn k (b_insts b) = raw :: rest ->
  pending_check (b_insts b) k = None ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  cursor_witness md f b k = Some (fa,extra) ->
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  f_p fa = Tmp (hint_name h) ->
  cursor_emitter sy f pl = Some (ReuseAllocated rc) ->
  option_map fst (located_lines sy f pl ordinal k) = Some first ->
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp (hint_name h))) = Some ac ->
  scalar_payload ac = Some z ->
  location_table a code (symbol spec) table ->
  check_hint f pl rc table first h = true ->
  claims_at table first h fa extra = true ->
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall n v,
    arrives rt hs (symbol spec) code (initial w) n
      (first + reuse_offset (ReuseAllocated rc) (Tmp (hint_name h)) ac)%nat v ->
    measured_payload a w rt hs code first rc ac h x off need z n v.
Proof.
  intros spec a Valid Fn Block Here Pending Raw Witness Lower Emit
    Pointer Context Location Selected Scalar Rows Hint Claims w rt hs Layout Poll n v Seen.
  pose proof (cursor_site_selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Valid Fn Block Here Pending Raw Witness Lower Emit) as Site.
  destruct (cursor_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Here Raw Witness Site Pointer Context Location Selected Scalar)
    as (_ & Width & Visits).
  exact (measured_visit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Lower Rows Hint Claims Width w rt hs Layout Poll n v (Visits _ _ _ _ _ _ Seen)).
Qed.
