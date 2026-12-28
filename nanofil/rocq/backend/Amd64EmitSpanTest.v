(** A [[span_test|span test]] branches to a local label
    when either endpoint lies outside the object. Its
    only memory access after loading the pointer is
    the read of the upper bound. We account for that
    read using the preceding null test. The result
    is an ordinary integer and adds no permission. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain Amd64EmitLiteral
  Amd64EmitBounds Amd64AllocatedHome Amd64EmitStack Amd64EmitIntegerLoad Amd64LoopGuard Amd64EmitArrival
  Amd64EmitSequence Amd64EmitFrame Amd64EmitHomes Amd64EmitHeader Amd64EmitFailure Amd64ByteFamily Emit Amd64EmitOperand
  Amd64EmitSpan Amd64AuditGuard Amd64EmitSetup Amd64EmitJump Amd64EmitRoute Amd64EmitInline Text.
From Backend Require Amd64RawLoad Amd64RawStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Forming the endpoints

    A small displacement fits in the address expression.
    A larger one takes a move and an indexed address
    calculation. Both forms use only scratch registers
    and preserve the nonzero fact about the capability. *)

Definition endpoint_rows (pre k : knowledge) off :=
  if (int32_min <=? off) && (off <=? int32_max)
  then [Some pre] else [Some pre;Some k].

Lemma narrow_endpoint a code cx table pc pre k off name dst :
  fits_signed S32 off = true -> spells name dst ->
  extends_claims k (learn a code pc cx pre) ->
  known_reg (words k) dst = None ->
  segment a code cx table pc pre [ins "lea" "q" [mem off "rax";reg name]]
    [Some pre] (Some k).
Proof.
  intros Fits Name Learned Scratch.
  set (op := Lea (mkAddress RAX off) dst).
  assert (Decode : audit_decode (ins "lea" "q" [mem off "rax";reg name]) = Some op).
  { unfold op. unfold spells in Name. lazy -[fits_signed register]. now rewrite Fits, Name. }
  apply segment_next. eapply explain_less with (full := propagate op None k).
  - apply (explain_instruction _ _ _ _ _ _ _ _ _ Decode Learned). reflexivity.
  - apply drop_register. exact Scratch.
Qed.

Lemma wide_endpoint a code cx table pc pre k off name dst :
  spells name dst -> extends_claims k (learn a code pc cx pre) ->
  known_reg (words k) dst = None -> known_reg (words k) RSI = None ->
  segment a code cx table pc pre
    [ins "movabs" "q" [imm (off mod two64);reg "rsi"];
     ins "lea" "q" [mem_index 0 "rax" "rsi";reg name]]
    [Some pre;Some k] (Some k).
Proof.
  intros Name Learned Scratch Index.
  assert (Fits : wide_immediate_fits (off mod two64) = true).
  { pose proof (Z.mod_pos_bound off two64 eq_refl).
    change ((-two63 <=? off mod two64) && (off mod two64 <? two64) = true).
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. unfold two63. lia. }
  eapply segment_cons with (mid := k).
  - set (op := Ordinary (IMov S64 (SImm (off mod two64)) RSI)).
    assert (Decode : audit_decode (ins "movabs" "q" [imm (off mod two64);reg "rsi"]) = Some op).
    { unfold op. revert Fits. generalize (off mod two64). intros z Small.
      lazy -[wide_immediate_fits]. now rewrite Small. }
    apply segment_next. eapply explain_less with (full := propagate op None k).
    + apply (explain_instruction _ _ _ _ _ _ _ _ _ Decode Learned). reflexivity.
    + exact (forget_scratch _ _ Index).
  - set (op := IndexedLea (mkAddress RAX 0) RSI dst).
    assert (Decode : audit_decode (ins "lea" "q" [mem_index 0 "rax" "rsi";reg name]) = Some op).
    { unfold op. unfold spells in Name. lazy -[register]. now rewrite Name. }
    apply segment_next. eapply explain_less with (full := propagate op None k).
    + eapply (explain_instruction _ _ _ _ k k _ op); [exact Decode|apply learned_extends|reflexivity].
    + exact (forget_scratch _ _ Scratch).
Qed.

Lemma endpoint a code cx table pc pre k off name dst :
  spells name dst -> extends_claims k (learn a code pc cx pre) ->
  known_reg (words k) dst = None -> known_reg (words k) RSI = None ->
  segment a code cx table pc pre (span_end off name) (endpoint_rows pre k off) (Some k).
Proof.
  intros Name Learned Scratch Index. unfold span_end, endpoint_rows.
  destruct (_ && _) eqn:Short.
  - eapply narrow_endpoint; [|exact Name|exact Learned|exact Scratch].
    rewrite andb_true_iff, !Z.leb_le in Short.
    change ((-2147483648 <=? off) && (off <? 2147483648) = true).
    rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. unfold int32_min, int32_max in *. lia.
  - exact (wide_endpoint _ _ _ _ _ _ _ _ _ _ Name Learned Scratch Index).
Qed.


(** ## The edge that proves a header read safe

    The zero branch skips both address calculations.
    Fallthrough gives the first one a nonzero capability.
    We keep that fact through the comparison with the
    lower bound and use it to authorize the header read. *)

Lemma compare_header a code cx pc k root :
  known_reg (words k) RCX = Some (Origin root 0) ->
  known_root (claims k) root = true ->
  explains a code cx pc k (ins "cmp" "q" [mem (-16) "rcx";reg "rax"]) k [None].
Proof.
  intros Lower Known.
  set (op := CompareMemory (RegisterLeft S64 RAX) (mkAddress RCX (-16))).
  assert (Safe : permission a k op = Some None).
  { change (check_operand a k op (mkAddress RCX (-16)) 8 Read = Some None).
    unfold check_operand, address_origin. cbn [address_base address_displacement].
    rewrite Lower. cbn [offset_origin area_of allow_origin allow_header]. now rewrite Known. }
  eapply (explain_instruction a code cx pc k k _ op); [reflexivity|apply learned_extends|].
  unfold local_transfer. rewrite Safe. now destruct k as [[regs slots] cs].
Qed.

Definition probe_lines fail done lo hi :=
  nonzero_lines fail ++ span_end lo "rdx" ++
  [ins "cmp" "q" [reg "rcx";reg "rdx"]; ins0 "jb" [sym fail]] ++ span_end hi "rax" ++
  [ins "cmp" "q" [reg "rdx";reg "rax"]; ins0 "jbe" [sym fail];
   ins "cmp" "q" [mem (-16) "rcx";reg "rax"]; ins0 "ja" [sym fail];
   ins "mov" "l" [imm 1;reg "eax"]; ins0 "jmp" [sym done]].

Definition probe_rows k root lo hi :=
  let m := grant k (Nonzero root) in
  [Some k;Some k] ++ endpoint_rows k m lo ++
    [Some m;Some m] ++ endpoint_rows m m hi ++ repeat (Some m) 6.

Record probe_ready a k root : Prop := {
  probe_supplied : supplied a root = true;
  probe_lower : known_reg (words k) RCX = Some (Origin root 0);
  probe_addr : known_reg (words k) RAX = None;
  probe_lo : known_reg (words k) RDX = None;
  probe_offset : known_reg (words k) RSI = None
}.

Lemma probe_at a code cx table pc k root fail done lo hi :
  probe_ready a k root ->
  checked_edge weaker table k (label_pc code fail) = true ->
  checked_edge weaker table k (label_pc code done) = true ->
  nonzero_before code (pc + 2) = true ->
  segment a code cx table pc k (probe_lines fail done lo hi) (probe_rows k root lo hi) None.
Proof.
  intros [Root Lower Addr Lo Index] Failure Success Branch.
  set (m := grant k (Nonzero root)).
  pose proof (stronger_edge _ _ _ _ (grant_weaker _ (Nonzero root)) Failure) as Failed.
  pose proof (stronger_edge _ _ _ _ (grant_weaker _ (Nonzero root)) Success) as Done.
  unfold probe_lines, probe_rows. fold m.
  eapply (segment_join _ _ _ _ _ _ _ [Some k;Some k] k).
  - eapply segment_cons with (mid := k).
    + apply segment_next, explain_local. now destruct k as [[regs slots] cs].
    + eapply segment_test; [apply explain_local; now destruct k|exact Failure].
  - eapply segment_join with (mid := m).
    + exact (endpoint _ _ _ _ _ _ _ lo "rdx" RDX eq_refl
        (grant_nonzero _ _ _ _ _ _ Branch Root Lower) Lo Index).
    + eapply segment_join with (mid := m).
      * eapply segment_cons with (mid := m).
        -- apply segment_next, explain_local. now destruct m as [[regs slots] cs].
        -- eapply segment_test; [apply explain_local; now destruct m|exact Failed].
      * eapply segment_join with (mid := m).
        -- exact (endpoint _ _ _ _ _ _ m hi "rax" RAX eq_refl
             (learned_extends _ _ _ _ _) Addr Index).
        -- cbn [repeat].
           eapply segment_cons with (mid := m).
           { apply segment_next, explain_local. now destruct m as [[regs slots] cs]. }
           eapply segment_cons with (mid := m).
           { eapply segment_test; [apply explain_local; now destruct m|exact Failed]. }
           eapply segment_cons with (mid := m).
           { apply segment_next. apply (compare_header _ _ _ _ _ root); [exact Lower|].
             apply claim_root_known. now left. }
           eapply segment_cons with (mid := m).
           { eapply segment_test; [apply explain_local; now destruct m|exact Failed]. }
           eapply segment_cons with (mid := m).
           { apply (scratch_immediate _ _ _ _ _ _ _ S32 1 RAX); [reflexivity|exact Addr]. }
           now apply segment_jump.
Qed.


Lemma probe_sequence a code cx table k root fail done lo hi :
  probe_ready a k root ->
  checked_edge weaker table k (label_pc code fail) = true ->
  checked_edge weaker table k (label_pc code done) = true ->
  sequence_ok a code cx table k (probe_lines fail done lo hi) (probe_rows k root lo hi) None.
Proof.
  intros Ready Failure Success. apply sequence_plain.
  - unfold probe_lines, nonzero_lines, span_end.
    destruct (_ && _); destruct (_ && _); repeat constructor.
  - apply self_edge.
  - intro pc. split.
    + unfold probe_lines, probe_rows, span_end, endpoint_rows.
      destruct (_ && _); destruct (_ && _); reflexivity.
    + intros Here.
      assert (Test : nonzero_before code (pc + 2) = true).
      { apply nonzero_before_spec. exists pc,fail. split; [reflexivity|].
        unfold probe_lines in Here. apply placed_append in Here as [Start _].
        now apply placed_instructions. }
      exact (proj2 (probe_at _ _ _ _ pc _ _ _ _ lo hi Ready Failure Success Test) Here).
Qed.

(** ## Joining the two answers

    The successful path sets EAX to one and skips
    the instruction that clears it. Both edges can
    drop the temporary nonzero fact. They supply
    the same state when execution reaches the store
    of the answer. *)

Definition probe_parts cx b i lo hi k root post :=
  let local_ := local_label cx b (decimal i) in
  [Steps (probe_lines (local_ "span0") (local_ "span1") lo hi) (probe_rows k root lo hi);
   Mark i "span0" post;
   Steps [ins "xor" "l" [reg "eax";reg "eax"]] [Some post];
   Mark i "span1" post].

Lemma probe_index cx b i lo hi k root post :
  indexed_by (eq i) (probe_parts cx b i lo hi k root post).
Proof.
  intros j tag v [Bad|[First|[Bad|[First|[]]]]]; try discriminate.
  all: injection First as <- <- <-; split; [reflexivity|].
  all: intros other [Bad|[Next|[Bad|[Next|[]]]]]; try discriminate; now injection Next.
Qed.

Theorem certified_probe a code cx table b i lo hi k root post :
  probe_ready a k root -> weaker k post = true ->
  known_reg (words post) RAX = None ->
  inline_ok a code cx table b k (probe_parts cx b i lo hi k root post) post.
Proof.
  intros Ready Less Scratch r out Links Tail.
  pose proof (mark_edge _ _ _ _ _ _ i "span0" post Links (or_intror (or_introl eq_refl))) as Zero.
  pose proof (mark_edge _ _ _ _ _ _ i "span1" post Links
    (or_intror (or_intror (or_intror (or_introl eq_refl))))) as Done.
  unfold probe_parts in *. cbn [prepend_parts].
  eapply route_before with (mid := post).
  - apply sequence_closed.
    exact (probe_sequence _ _ _ _ _ _ _ _ _ _ Ready
      (stronger_edge _ _ _ _ Less Zero) (stronger_edge _ _ _ _ Less Done)).
  - split; [apply sequence_nil|]. apply route_checked.
    eapply route_before with (mid := post).
    + apply sequence_one; [exact I|]. intro pc. now apply Amd64EmitInitialize.clear_eax.
    + split; [apply sequence_nil|]. now apply route_checked.
Qed.


(** ## The allocated instruction

    The caller of this rule proves that loading
    the pointer puts its lower bound in RCX. The
    rule works with any home chosen for the result.
    The code projection must agree with the emitter
    for both the spill case and the register case. *)

Definition span_parts rc b i lo hi v d rows k root post :=
  [Steps (rflight_load rc v) rows] ++
  probe_parts (rc_cx rc) b i lo hi k root post ++
  [Steps (rstore_key rc "rax" (KTmp d)) [Some post]].

Lemma span_listing rc b i lo hi v d rows k root post :
  let body := span_parts rc b i lo hi v d rows k root post in
  inline_code (rc_cx rc) b body = rspan_test_lines rc b (decimal i) lo hi v d /\
  indexed_by (eq i) body.
Proof.
  intro body. split.
  - unfold body, span_parts, probe_parts, probe_lines, nonzero_lines, inline_code, rspan_test_lines.
    cbn [flat_map part_lines app]. rewrite app_nil_r, <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity.
  - intros j tag state. unfold body, span_parts. rewrite !in_app_iff.
    intros [[Bad|[]]|[Here|[Bad|[]]]]; try discriminate.
    destruct (probe_index _ _ _ _ _ _ _ _ _ _ _ Here) as [Same Unique].
    split; [exact Same|]. intro other. rewrite !in_app_iff.
    intros [[Bad|[]]|[More|[Bad|[]]]]; try discriminate. exact (Unique _ More).
Qed.

Theorem certified_span_test a code table rc n b i lo hi v d rows pre k root post :
  active_frame a rc n ->
  sequence_ok a code (rc_cx rc) table pre (rflight_load rc v) rows (Some k) ->
  probe_ready a k root -> weaker k post = true ->
  known_reg (words post) RAX = None -> base_known post -> free_target rc d post ->
  inline_ok a code (rc_cx rc) table b pre (span_parts rc b i lo hi v d rows k root post) post.
Proof.
  intros Active Load Ready Less Scratch Base Free. unfold span_parts.
  eapply inline_join; [apply inline_steps; exact Load|].
  eapply inline_join; [exact (certified_probe _ _ _ _ _ _ _ _ _ _ _ Ready Less Scratch)|].
  apply inline_steps. exact (save_integer _ _ _ _ _ _ _ "rax" RAX Active Base Free eq_refl eq_refl).
Qed.
