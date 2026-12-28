(** We generate the certificate for a whole list of
    selected instructions. The same pass handles checks,
    touches and accesses with an earlier justification.
    We prove that it supplies the permissions and the
    live words needed at the jump, for any accepted
    register allocation. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Abi Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitArrival
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof
  Amd64EmitHomes Amd64EmitEdges Amd64EmitLiveness Amd64EmitAllocation
  Amd64WordSubset Amd64WordEvidence Amd64WordSelection Amd64WordContract Amd64WordState
  Amd64EmitLiteral Amd64EmitWordStep Amd64WordAddress Amd64EmitIntegerStore Amd64WordData Amd64Survives Amd64AllocatedCollision
  Amd64WordBudget Amd64AuditInterface Amd64EmitSequence Amd64EmitInline
  Amd64EmitSpanTest Amd64WordProbe.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## One selected instruction

    The emitter can implement a check and its immediate
    access in one instruction group. A later group can
    skip the check. We follow that choice in the plan
    and carry the new permission to all later groups. *)

Definition site_rows rc p keep cs fi :=
  match fi with
  | FFused (Check _ size r al) ac =>
      test_rows rc p cs None size r al ++ data_rows rc p keep (word_claims cs size r al) ac
  | FFused (HalfCheck bd _ size r al) ac =>
      test_rows rc p cs (Some bd) size r al ++ data_rows rc p keep (word_claims cs size r al) ac
  | FReused ac =>
      reused_rows rc p cs (Fuse.access_offset ac) ++ data_rows rc p keep cs ac
  | _ => []
  end.

Lemma site_test_rows rc p keep cs side size r al ac :
  site_rows rc p keep cs (FFused (test_opcode side size r al) ac) =
  test_rows rc p cs side size r al ++ data_rows rc p keep (word_claims cs size r al) ac.
Proof. now destruct side. Qed.

Definition guarded_site code table rc fi :=
  forall kind, inst_check_kind (PInst fi) = Some kind -> handler_edge code table rc kind.

Lemma emitted_check rc b i p side size r al ac cs f :
  (ac = ATouch (at_pointer p) \/ word_data f p RDX cs ac) ->
  reinst_lines rc b (EPlain i (PInst (FFused (test_opcode side size r al) ac))) =
    (rflight_load rc (Tmp p) ++ guard_lines (rc_cx rc) side size r al) ++
    rraw_access rc b (Text.decimal i) ac.
Proof.
  intro Form. rewrite <- app_assoc.
  destruct Form as [->|Data]; [now destruct side|]. now destruct side, Data.
Qed.

Lemma emitted_reuse rc b i p ac cs f :
  word_data f p RDX cs ac ->
  reinst_lines rc b (EPlain i (PInst (FReused ac))) =
    reused_address rc p (Fuse.access_offset ac) ++ rraw_access rc b (Text.decimal i) ac.
Proof. intro Data. now destruct Data. Qed.

Lemma data_instructions rc b index f p cs ac :
  word_data f p RDX cs ac ->
  Forall instruction_only (rraw_access rc b index ac).
Proof.
  intro Data. destruct Data as [d k t off Int _ _|w v off Int _ _].
  - exact (load_instructions _ _ _ _ Int).
  - exact (Amd64EmitIntegerStore.store_instructions _ _ _ Int).
Qed.

Definition memory_site fi :=
  match fi with FFused _ _ | FReused _ => True | _ => False end.

Lemma site_instructions rc b i f p cs fi :
  word_rule f p RCX RDX cs fi -> memory_site fi ->
  Forall instruction_only (reinst_lines rc b (EPlain i (PInst fi))).
Proof.
  intros Rule Access. destruct Rule as [side size r al ac Limit Zero Form Prior|ac Data Range|]; try contradiction.
  - rewrite (emitted_check _ _ _ _ side _ _ _ _ _ _ Form).
    rewrite !Forall_app. split.
    + split; [apply pair_instructions|apply guard_instructions].
    + destruct Form as [->|Data]; [constructor|eapply data_instructions; exact Data].
  - rewrite (emitted_reuse _ _ _ _ _ _ _ Data).
    apply Forall_app. split; [|eapply data_instructions; exact Data].
    unfold reused_address. destruct (nm_find p (rc_reg rc)); [repeat constructor|].
    apply Forall_app. split; [apply temporary_instructions|].
    destruct (Fuse.access_offset ac =? 0); repeat constructor.
Qed.

Lemma memory_sequence a rc n f p code table b i cs keep fi :
  placed_words a rc n f p -> supplied a RCX = true ->
  word_rule f p RCX RDX cs fi ->
  preserves_address rc p keep fi ->
  guarded_site code table rc fi ->
  memory_site fi ->
  sequence_ok a code (rc_cx rc) table (word_state rc p true cs)
    (reinst_lines rc b (EPlain i (PInst fi))) (site_rows rc p keep cs fi)
    (Some (word_state rc p keep (after_word RCX RDX cs fi))).
Proof.
  intros Placed Root Rule Live Guards Access. constructor.
  - exact (site_instructions _ _ _ _ _ _ _ Rule Access).
  - destruct Rule; [rewrite site_test_rows; apply self_edge| |contradiction].
    cbn [site_rows]. unfold reused_rows. destruct (nm_find p (rc_reg rc)); apply self_edge.
  - intro pc.
    destruct Rule as [side size r al ac Limit Zero Form Prior|ac Data Range|]; try contradiction.
    + rewrite (emitted_check _ _ _ _ side _ _ _ _ _ _ Form).
      rewrite site_test_rows, after_test_word. eapply arrival_join.
      * eapply (check_address _ _ _ _ _ _ _ _ _ _ _ _ _ Placed Root Limit Prior).
        apply Guards. now destruct side.
      * apply ordinary_segment. exact (after_check _ _ _ _ _ _ _ _ _ _ _ _ _ Placed Zero Form Live).
    + rewrite (emitted_reuse _ _ _ _ _ _ _ Data).
      cbn [site_rows after_word]. eapply arrival_join; apply ordinary_segment.
      * exact (reload_address _ _ _ _ _ _ _ _ _ _ Placed Range).
      * exact (raw_access_rows _ _ _ _ _ _ _ _ _ _ _ _ _ Placed Data Live).
Qed.

Definition site_parts rc p b i keep cs fi :=
  match fi with
  | FPlain (Let d W (SpanTest lo hi) [Tmp x]) => probe_site rc x b i keep cs d lo hi
  | _ => [Steps (reinst_lines rc b (EPlain i (PInst fi))) (site_rows rc p keep cs fi)]
  end.

Lemma site_listing rc p b i keep cs fi f start :
  word_rule f p RCX RDX start fi ->
  let body := site_parts rc p b i keep cs fi in
  inline_code (rc_cx rc) b body = reinst_lines rc b (EPlain i (PInst fi)) /\
  indexed_by (eq i) body.
Proof.
  intro Rule. destruct Rule.
  - split; [apply app_nil_r|apply steps_indexed].
  - split; [apply app_nil_r|apply steps_indexed].
  - exact (span_listing _ _ _ _ _ _ _ _ _ _ _).
Qed.

Theorem certified_site a rc n f p code table b i cs keep fi :
  placed_words a rc n f p -> supplied a RCX = true ->
  word_rule f p RCX RDX cs fi ->
  preserves_address rc p keep fi ->
  guarded_site code table rc fi ->
  inline_ok a code (rc_cx rc) table b (word_state rc p true cs)
    (site_parts rc p b i keep cs fi) (word_state rc p keep (after_word RCX RDX cs fi)).
Proof.
  intros Placed Root Rule Live Guards.
  pose proof (memory_sequence _ _ _ _ _ _ _ b i _ _ _ Placed Root Rule Live Guards) as Raw.
  destruct Rule.
  - apply inline_steps. exact (Raw I).
  - apply inline_steps. exact (Raw I).
  - eapply probe_checked; [exact Placed|exact Root|assumption|].
    apply (Live d). now left.
Qed.


(** ## Lists of instructions

    Every retained instruction uses the pointer. The
    plan leaves an empty action where a range test lost
    its last user. We skip these actions when deciding
    whether the emitter still needs the address. *)

Fixpoint before_body (at_jump : bool) (es : list einst) :=
  match es with
  | [] => at_jump
  | EPlain _ (PAbi []) :: tail => before_body at_jump tail
  | _ => true
  end.

Fixpoint certify_body rc p b at_jump cs es :=
  match es with
  | [] => []
  | EPlain _ (PAbi []) :: tail => certify_body rc p b at_jump cs tail
  | EPlain i (PInst fi) :: tail =>
      site_parts rc p b i (before_body at_jump tail) cs fi ++
      certify_body rc p b at_jump (after_word RCX RDX cs fi) tail
  | _ => []
  end.

Definition body_handlers code table rc es :=
  forall i fi, In (EPlain i (PInst fi)) es -> guarded_site code table rc fi.

Lemma emitted_head rc b ei es :
  reinsts_lines_acc rc b (ei :: es) [] =
    reinst_lines rc b ei ++ reinsts_lines_acc rc b es [].
Proof.
  assert (Acc : forall tail acc,
    reinsts_lines_acc rc b tail acc = rev acc ++ reinsts_lines_acc rc b tail []).
  { induction tail as [|x xs IH]; intro acc.
    - cbn [reinsts_lines_acc]. unfold rev'. now rewrite <- !rev_alt, app_nil_r.
    - cbn [reinsts_lines_acc]. rewrite (IH (rev_append _ acc)), (IH (rev_append _ [])).
      rewrite !rev_append_rev, !rev_app_distr, !rev_involutive. now rewrite app_assoc. }
  cbn [reinsts_lines_acc]. rewrite Acc, rev_append_rev, rev_app_distr, rev_involutive.
  reflexivity.
Qed.

Lemma body_listing rc p b keep cs i ins f start out :
  plan_rules f p RCX RDX start ins out ->
  let es := select_words i ins in
  let body := certify_body rc p b keep cs es in
  inline_code (rc_cx rc) b body = reinsts_lines_acc rc b es [] /\
  indexed_by (Z.le i) body.
Proof.
  revert i cs start. induction ins as [|pi rest IH]; intros i cs start Rules es body.
  - split; [reflexivity|intros j tag k Member; contradiction].
  - destruct Rules as [Head More]. destruct Head as [fi Present|].
    2: { destruct (IH (i + 1) cs _ More) as [Tail Later].
         unfold body, es. cbn [select_words certify_body]. split.
         - rewrite emitted_head. exact Tail.
         - intros j tag k Member. destruct (Later j tag k Member) as [Bound Unique].
           split; [lia|exact Unique]. }
    destruct (IH (i + 1) (after_word RCX RDX cs fi) _ More) as [Tail Later].
    destruct (site_listing rc p b i (before_body keep (select_words (i + 1) rest)) cs fi _ _ Present)
      as [Head This].
    unfold body, es. cbn [select_words certify_body]. split.
    + unfold inline_code in *. rewrite flat_map_app, Head, Tail, emitted_head. reflexivity.
    + exact (indexed_cons _ _ _ This Later).
Qed.

Definition live_at_jump tm rm p last := retain rm (pointer_number tm p) last.

Lemma later_writes tm rm ei es last :
  separate_writes rm (map (number_site tm) (ei :: es)) last ->
  separate_writes rm (map (number_site tm) es) last.
Proof.
  intros Writes before i after Eq.
  apply (Writes (number_site tm ei :: before) i after). cbn [map app]. now rewrite Eq.
Qed.

Lemma body_demand f p pl rc tm rm last i cs ins out :
  word_assignment f p pl rc tm rm ->
  plan_rules f p RCX RDX cs ins out ->
  let es := select_words i ins in
  separate_writes rm (map (number_site tm) es) last ->
  needs_pointer tm rm p last es = before_body (live_at_jump tm rm p last) es.
Proof.
  intros Assigned. revert i cs.
  induction ins as [|pi rest IH]; intros i cs Rules es Writes; [reflexivity|].
  destruct Rules as [Rule More]. destruct Rule as [fi Present|].
  - exact (proj1 (word_liveness _ _ _ _ _ _ _ _ _ _ _ _ _ Assigned Present Writes)).
  - exact (IH (i + 1) cs More (later_writes _ _ _ _ _ Writes)).
Qed.

Theorem certified_body a rc n f p pl tm rm code table b last i cs ins out :
  active_frame a rc n -> word_assignment f p pl rc tm rm ->
  supplied a RCX = true ->
  plan_rules f p RCX RDX cs ins out ->
  let es := select_words i ins in
  let keep := live_at_jump tm rm p last in
  separate_writes rm (map (number_site tm) es) last ->
  body_handlers code table rc es ->
  inline_ok a code (rc_cx rc) table b (word_state rc p (before_body keep es) cs)
    (certify_body rc p b keep cs es) (word_state rc p keep out).
Proof.
  intros Active Assigned Root.
  pose proof (ready_layout _ _ _ _ _ _ Assigned) as Layout.
  assert (Placed : placed_words a rc n f p) by now split.
  revert i cs. induction ins as [|pi rest IH]; intros i cs Rules es keep Writes Handlers.
  - eapply inline_weaken; [apply inline_nil|].
    apply (smaller_state f); [exact Layout|trivial|exact Rules].
  - destruct Rules as [Rule Tail]. destruct Rule as [fi Head|].
    2: { apply (IH (i + 1) cs Tail (later_writes _ _ _ _ _ Writes)).
         intros j next Member. apply (Handlers j). now right. }
    destruct (word_liveness _ _ _ _ _ _ _ _ _ _ _ _ _ Assigned Head Writes)
      as (_ & Protect & Later).
    fold select_words in Protect, Later.
    rewrite (body_demand _ _ _ _ _ _ _ _ _ _ _ Assigned Tail Later) in Protect.
    unfold es in *. cbn [select_words certify_body].
    eapply inline_join.
    + exact (certified_site _ _ _ _ _ _ _ _ _ _ _ _
        Placed Root Head Protect (Handlers i fi (or_introl eq_refl))).
    + eapply IH; [exact Tail|exact Later|]. intros j next Member. apply (Handlers j). now right.
Qed.


(** ## The rows needed at a jump

    A block can have more permissions at its end than
    its successors require. The certificate keeps the
    union of the successor requirements. Each entry
    uses the live facts from validation and, when the
    function uses half checks, the earlier bounds
    available on every incoming path. *)

Record body_context := BodyContext {
  block_claims : name -> list claim;
  keep_at_block : name -> bool;
  keep_at_jump : eblock -> bool
}.

Definition body_context_for md f p pl tm rm :=
  let facts := native_facts md f in
  BodyContext
    (fun l => word_spans RCX RDX (facts l))
    (fun l => retain rm (pointer_number tm p) (header_live pl tm rm l))
    (fun eb => live_at_jump tm rm p (jump_live pl tm rm eb)).

Definition jump_claims bc eb :=
  flat_map (fun t => block_claims bc (edge_label t)) (ejump_targets (eb_jump eb)).

Definition block_input rc p bc l :=
  word_state rc p (keep_at_block bc l) (block_claims bc l).

Definition jump_input rc p bc eb :=
  word_state rc p (keep_at_jump bc eb) (jump_claims bc eb).

Definition instruction_parts rc p bc eb :=
  certify_body rc p (eb_label eb) (keep_at_jump bc eb) (block_claims bc (eb_label eb)) (eb_insts eb).

Definition all_handlers code table rc pl :=
  forall kind, In kind (access_check_kinds (pl_blocks pl)) -> handler_edge code table rc kind.

Lemma selected_targets md f p pl b eb :
  selected_block md f p pl b eb ->
  ejump_targets (eb_jump eb) = Validate.jump_targets (b_jump b).
Proof.
  intros (_ & _ & Jump & _). rewrite Jump. destruct (b_jump b); try reflexivity.
  all: destruct (fn_ret f); try reflexivity.
  cbn [lower_jump]. destruct (existsb returned_float ks); reflexivity.
Qed.

Lemma required_claims md f p pl tm rm b eb out :
  selected_block md f p pl b eb ->
  passes_claims (native_facts md f) b out ->
  incl (jump_claims (body_context_for md f p pl tm rm) eb) (word_spans RCX RDX out).
Proof.
  intros Selected Carries c Here.
  apply in_flat_map in Here as (t & Edge & Use).
  rewrite (selected_targets _ _ _ _ _ _ Selected) in Edge.
  specialize (Carries t Edge).
  exact (word_spans_incl _ _ _ _ Carries c Use).
Qed.


Theorem selected_body md f p pl rc tm rm n a code table b eb :
  active_frame a rc n -> word_assignment f p pl rc tm rm ->
  supplied a RCX = true -> all_handlers code table rc pl ->
  In eb (allocated_blocks pl) -> selected_block md f p pl b eb ->
  let bc := body_context_for md f p pl tm rm in
  inline_ok a code (rc_cx rc) table (eb_label eb) (block_input rc p bc (eb_label eb))
    (instruction_parts rc p bc eb) (jump_input rc p bc eb).
Proof.
  intros Active Assigned Root Handlers Member Selected bc.
  pose proof (ready_layout _ _ _ _ _ _ Assigned) as Layout.
  pose proof (flow_rules _ _ _ _ _ _ Assigned _ Member) as Flow.
  pose proof (writes_live _ _ _ _ Flow) as Writes.
  assert (Safe : body_handlers code table rc (eb_insts eb)).
  { intros i fi Site kind Hit. apply Handlers.
    exact (selected_handler _ _ _ _ _ _ _ _ _ Selected Site Hit). }
  pose proof (required_claims md f p pl tm rm b eb) as Requirements.
  pose proof Selected as OriginBlock.
  destruct Selected as (Label & Empty & Jump & ins & Body & Source & Rules).
  destruct (Rules RCX RDX) as (out & Carries & List).
  rewrite Body in Writes, Safe.
  pose proof (certified_body _ _ _ _ _ _ _ _ code table (eb_label eb) _ _ _ _ _
    Active Assigned Root List Writes Safe) as Done.
  unfold instruction_parts, jump_input. rewrite Body.
  cbn [bc body_context_for keep_at_jump].
  assert (Entry : block_claims bc (eb_label eb) =
    word_spans RCX RDX (native_facts md f (b_label b))) by now rewrite Label.
  rewrite Entry.
  eapply inline_enter.
  - eapply inline_weaken; [exact Done|].
    apply (smaller_state f); [exact Layout|trivial|exact (Requirements _ OriginBlock Carries)].
  - unfold block_input. apply (smaller_state f); [exact Layout| |rewrite Entry; apply incl_refl].
    rewrite <- (body_demand _ _ _ _ _ _ _ _ _ _ _ Assigned List Writes).
    rewrite <- Body. exact (takes_live _ _ _ _ Flow (pointer_number tm p)).
Qed.


(** ## The body theorem for the emitter

    We obtain the root register from the calling
    convention, the placement from the register validator
    and the access permissions from the IR validator.
    The surrounding function still has to provide the
    edges to its failure handlers. *)

Lemma word_interface md f p sy pl :
  Validate.valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  lower_function sy f = Some pl -> incoming_registers pl = [RCX].
Proof.
  intros Valid Fn Sub Lower. unfold incoming_registers.
  rewrite (lowered_words _ _ _ Lower), (proj2 (proj2 (supported_convention _ _ Sub))),
    (proj1 (word_plan _ _ _ _ _ Valid Fn Sub Lower)).
  destruct (proj1 Sub) as (tail & -> & Fit). pose proof (input_capabilities p _ Fit) as Caps.
  cbv zeta in Caps. unfold pointer_params in Caps.
  destruct (typed_locations _ _) as [[ls _] _]. exact Caps.
Qed.

Definition word_bounds_for pl rc := bounds (from_plan pl (rc_cx rc)).

Record ready_body md f p pl rc tm rm : Prop := {
  assigned_words : word_assignment f p pl rc tm rm;
  ordinary_frame : active_frame (word_bounds_for pl rc) rc (root_count (entry_plan f pl));
  word_authority : supplied (word_bounds_for pl rc) RCX = true;
  chosen_blocks : Forall2 (selected_block md f p pl) (fn_blocks f) (allocated_blocks pl)
}.

Theorem validated_body md f p sy pl tm cm ns count rm framed :
  Validate.valid md = Some true -> In (IFunc f) md -> supported_function p f ->
  fits_budget f -> lower_function sy f = Some pl -> numbering f = (tm,cm,ns,count) ->
  valid_alloc cm (parameters f tm) (numbered_blocks pl tm) rm = true ->
  ready_body md f p pl (assigned_context sy f pl (rev' ns) cm rm framed) tm rm.
Proof.
  intros Valid Fn Sub Fits Lower Numbers Pass.
  pose proof (accepted_words _ _ _ _ _ _ _ _ _ _ framed Valid Fn Sub Lower Numbers Pass) as Assigned.
  constructor.
  - exact Assigned.
  - constructor.
    + exact (ready_frame _ _ _ _ _ _ Assigned).
    + reflexivity.
    + exact (word_frame_limit _ _ _ _ _ _ _ _ _ Valid Fn Sub Lower Fits).
  - unfold word_bounds_for, supplied. cbn [from_plan bounds root_registers].
    now rewrite (word_interface _ _ _ _ _ Valid Fn Sub Lower).
  - exact (word_selection _ _ _ _ _ Valid Fn Sub Lower).
Qed.

Theorem all_bodies md f p pl rc tm rm code table :
  ready_body md f p pl rc tm rm ->
  all_handlers code table rc pl ->
  let bc := body_context_for md f p pl tm rm in
  forall eb, In eb (allocated_blocks pl) ->
  inline_ok (word_bounds_for pl rc) code (rc_cx rc) table (eb_label eb)
    (block_input rc p bc (eb_label eb)) (instruction_parts rc p bc eb) (jump_input rc p bc eb).
Proof.
  intros [Assigned Active Root Blocks] Handlers bc eb Member.
  destruct (paired_source _ _ _ _ Blocks Member) as (b & _ & Selected).
  exact (selected_body _ _ _ _ _ _ _ _ _ _ _ _ _
    Active Assigned Root Handlers Member Selected).
Qed.
