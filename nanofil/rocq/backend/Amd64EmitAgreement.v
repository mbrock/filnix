(** We prove that all references to an assembly label
    in the selected control flow agree on its entry
    facts. This justifies looking up the first matching
    label even when a branch crosses several blocks. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Abi Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims Amd64AuditDecode
  Amd64AuditAccess Amd64AuditPermit Amd64Poll Amd64AuditEffect Amd64AuditCheck Amd64AuditDirect
  Amd64AuditRegisters Amd64AuditSpans Amd64AuditTable Amd64AuditRun Amd64AuditABI
  Amd64AuditABIRun Amd64AuditWords Amd64EmitStable Amd64EmitReuse Amd64EmitLinear
  Amd64EmitTable Amd64EmitPath Amd64EmitLocal Amd64EmitChain
  Amd64Checks Amd64Guarded Amd64LoopGuard Amd64AuditGuard Amd64AuditFindGuard
  Amd64AuditOperand Amd64EmitSpan Amd64AuditArrival Amd64EmitBounds Amd64EmitHalf Amd64EmitPair Amd64EmitLinks
  Amd64EmitGraph Amd64EmitArrival Amd64EmitSequence Amd64EmitLayout
  Amd64AllocatedHome Amd64EmitFrame Amd64EmitBudget Amd64EmitStack RegsProof Amd64EmitHomes Amd64EmitSetup Amd64EmitSaves Amd64EmitHeader Amd64EmitInitialize Amd64EmitRestore Amd64EmitExit Amd64EmitFailure Amd64EmitPoll Amd64EmitRoute Amd64EmitJump Amd64EmitDestination Amd64EmitConditional Amd64EmitJumpRoute
  Amd64Survives Amd64StaticUsesLines Amd64EmitBlock Amd64EmitSafety Amd64EmitInline Amd64EmitBlocks Amd64BlockNames Amd64EmitNames Text.
From Backend Require PizlonatePollProof.
From Nanofil Require Walk.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Lemma same_block_name ebs b c :
  no_dups (map eb_label ebs) = true ->
  In b ebs -> In c ebs -> eb_label b = eb_label c -> b = c.
Proof.
  induction ebs as [|a rest IH]; [contradiction|].
  cbn [map no_dups]. rewrite andb_true_iff, negb_true_iff.
  intros [Fresh Unique] [<-|B] [<-|C] Eq; [reflexivity| | |now apply IH].
  - pose proof (Walk.mem_false _ _ Fresh _ (in_map eb_label _ _ C)) as Diff.
    now rewrite Eq, term_eqb_refl in Diff.
  - pose proof (Walk.mem_false _ _ Fresh _ (in_map eb_label _ _ B)) as Diff.
    now rewrite <- Eq, term_eqb_refl in Diff.
Qed.

Definition local_requirement gen eb index tag k :=
  (jump_index index /\ k = local_input (eb_jump eb) (before_jump gen eb) (starts_block gen) index) \/
  exists i, index = decimal i /\ In (Mark i tag k) (produce_insts gen eb).

(** A local label comes from either the final jump
    or a numbered instruction in the body. The latter
    can use a separate state for each tag. *)
Lemma local_agreement gen eb index tag k k' :
  indexed_by (Z.le 0) (produce_insts gen eb) ->
  local_requirement gen eb index tag k -> local_requirement gen eb index tag k' -> k = k'.
Proof.
  intros Indexed [ [Jump ->] | (i & -> & First)].
  - intros [[_ ->]|(j & Eq & Second)]; [reflexivity|].
    rewrite Eq in Jump. contradiction (jump_not_decimal _ Jump).
  - intros [[Jump _]|(j & Eq & Second)]; [contradiction (jump_not_decimal _ Jump)|].
    destruct (Indexed _ _ _ First) as [Pos Single].
    destruct (Indexed _ _ _ Second) as [Bound _].
    pose proof (PizlonatePollProof.decimal_injective _ _ Pos Bound Eq) as Same.
    subst j. now apply Single.
Qed.

Definition block_description rc gen eb f :=
  (frag_name f = block_label (rc_cx rc) (eb_label eb) /\
   frag_start f = starts_block gen (eb_label eb)) \/
  exists index tag, local_index index /\
    frag_name f = local_label (rc_cx rc) (eb_label eb) index tag /\
    local_requirement gen eb index tag (frag_start f).

Lemma describe_label rc gen ebs f :
  (forall eb, In eb ebs -> simple_jump rc (eb_jump eb)) ->
  In f (block_nodes rc gen ebs) ->
  exists eb, In eb ebs /\ block_description rc gen eb f.
Proof.
  intros All Here. destruct (node_origin _ _ _ _ Here) as (eb & rest & Member & Place).
  exists eb. split; [exact Member|]. destruct Place as [<-|Local].
  - left. now split.
  - right. unfold block_route in Local.
    destruct (inline_label _ _ _ _ _ Local) as [Exit|(i & tag & k & Part & Name & Start)].
    + destruct (jump_locals rc (eb_label eb) (following rest) (eb_jump eb)
        (before_jump gen eb) (starts_block gen) f (All _ Member) Exit)
        as (index & tag & Jump & Name & Start).
      exists index,tag. split; [now left|]. split; [exact Name|left; now split].
    + exists (decimal i),tag. split; [right; now exists i|]. split; [exact Name|].
      right. exists i. now rewrite Start.
Qed.

(** ## Names in the block table

    The lookup from an emitted block component to its
    source block uses the table from the plan. Both
    the component and the jump index are recoverable
    when the label is local. *)

Record named_graph rc gen pl : Prop := {
  planned_names : cx_blocks (rc_cx rc) = block_table (pl_blocks pl) 0 nm_empty;
  placed_names : map eb_label (allocated_blocks pl) = map pb_label (pl_blocks pl);
  distinct_blocks : no_dups (map eb_label (allocated_blocks pl)) = true;
  indexed_instructions : forall eb, In eb (allocated_blocks pl) ->
    indexed_by (Z.le 0) (produce_insts gen eb);
  described : forall f, In f (block_nodes rc gen (allocated_blocks pl)) ->
    exists eb, In eb (allocated_blocks pl) /\ block_description rc gen eb f
}.

Lemma planned_label rc gen pl eb :
  named_graph rc gen pl -> In eb (allocated_blocks pl) ->
  In (eb_label eb) (map pb_label (pl_blocks pl)).
Proof.
  intros Names Here. rewrite <- (placed_names _ _ _ Names). now apply in_map.
Qed.

Theorem block_agreement rc gen pl :
  named_graph rc gen pl -> agrees_at_labels (block_nodes rc gen (allocated_blocks pl)).
Proof.
  intros Names f g F G Same.
  destruct (described _ _ _ Names _ F) as (b & B & Left).
  destruct (described _ _ _ Names _ G) as (c & C & Right).
  pose proof (planned_names _ _ _ Names) as Table.
  pose proof (planned_label _ _ _ _ Names B) as InB.
  pose proof (planned_label _ _ _ _ Names C) as InC.
  destruct Left as [[Label State]|(i & t & Index & Label & State)],
    Right as [[Other Goal]|(j & u & Tag & Other & Goal)];
    rewrite Label, Other in Same.
  - rewrite State, Goal. now rewrite (block_labels_injective _ _ _ _ Table InB InC Same).
  - exfalso. exact (block_not_local _ _ _ _ _ Same).
  - exfalso. exact (block_not_local _ _ _ _ _ (eq_sym Same)).
  - destruct (indexed_labels_identify _ _ _ _ _ _ _ _ Table InB InC Index Tag Same)
      as [Block [-> ->]].
    pose proof (same_block_name _ _ _ (distinct_blocks _ _ _ Names) B C Block) as Equal.
    subst c. exact (local_agreement _ _ _ _ _ _ (indexed_instructions _ _ _ Names _ B) State Goal).
Qed.


(** ## Entry and exit names

    The fast entry has an external symbol. A local
    function can also have a direct entry, but both
    entries start with the same incoming facts. The
    exceptional exit and failure handlers start with
    the saved frame. *)

Definition fast_name rc init := impl_symbol (pl_sig init) (cx_name (rc_cx rc)).

Definition entry_nodes rc init rows :=
  let enter label := node label starts (rentry_lines rc init) rows in
  if has_private_entry init then
    [node (fast_name rc init) starts [] []; enter (private_label (cx_name (rc_cx rc)))]
  else [enter (fast_name rc init)].

Definition function_nodes rc gen pl init rows :=
  entry_nodes rc init rows ++ block_nodes rc gen (allocated_blocks pl) ++
  exit_nodes rc (access_check_kinds (pl_blocks pl)).

Lemma entry_name rc init rows f :
  In f (entry_nodes rc init rows) ->
  frag_start f = starts /\
  (frag_name f = fast_name rc init \/ frag_name f = function_label (rc_cx rc) "direct").
Proof.
  unfold entry_nodes. destruct (has_private_entry init).
  - intros [<-|[<-|[]]]; split; try reflexivity; [now left|now right].
  - intros [<-|[]]. split; [reflexivity|now left].
Qed.

Lemma fast_entry rc init rows :
  exists f, In f (entry_nodes rc init rows) /\ frag_name f = fast_name rc init /\ frag_start f = starts.
Proof.
  unfold entry_nodes. destruct (has_private_entry init); eexists; split; [now left|now split|now left|now split].
Qed.

Lemma exit_name rc kinds f :
  In f (exit_nodes rc kinds) ->
  exists s, frag_name f = function_label (rc_cx rc) s /\ s <> "direct".
Proof.
  intros [<-|Found].
  - exists "exc". split; [reflexivity|discriminate].
  - apply in_map_iff in Found as (kind & <- & _).
    exists ("fail." ++ kind_text kind)%string. split; [reflexivity|discriminate].
Qed.

Lemma shared_away rc gen pl f :
  named_graph rc gen pl -> In f (block_nodes rc gen (allocated_blocks pl)) ->
  (forall init, frag_name f <> fast_name rc init) /\
  (forall s, frag_name f <> function_label (rc_cx rc) s).
Proof.
  intros Names Here. destruct (described _ _ _ Names _ Here) as (eb & _ & Case).
  destruct Case as [[Label _]|(i & t & _ & Label & _)].
  - rewrite Label. split; [intros; discriminate|intro; apply block_not_shared].
  - rewrite Label. split; [intros; discriminate|intro; apply local_not_shared].
Qed.

Lemma combine_names fs gs :
  agrees_at_labels fs -> agrees_at_labels gs ->
  (forall f g, In f fs -> In g gs -> frag_name f <> frag_name g) ->
  agrees_at_labels (fs ++ gs).
Proof.
  intros Left Right Apart f g F G Same.
  apply in_app_or in F as [F|F]; apply in_app_or in G as [G|G].
  - exact (Left _ _ F G Same).
  - contradiction (Apart _ _ F G Same).
  - contradiction (Apart _ _ G F (eq_sym Same)).
  - exact (Right _ _ F G Same).
Qed.

Theorem agrees_in_function rc gen pl init rows :
  named_graph rc gen pl -> agrees_at_labels (function_nodes rc gen pl init rows).
Proof.
  intro Names. unfold function_nodes. apply combine_names.
  - intros f g F G _. rewrite (proj1 (entry_name _ _ _ _ F)).
    exact (eq_sym (proj1 (entry_name _ _ _ _ G))).
  - apply combine_names.
    + exact (block_agreement _ _ _ Names).
    + intros f g F G _. now rewrite (exit_start _ _ _ F), (exit_start _ _ _ G).
    + intros f g F G. destruct (exit_name _ _ _ G) as (s & -> & _).
      exact (proj2 (shared_away _ _ _ _ Names F) s).
  - intros f g F G. destruct (entry_name _ _ _ _ F) as [_ Kind].
    apply in_app_or in G as [Block|Exit].
    + destruct (shared_away _ _ _ _ Names Block) as [Public Shared].
      destruct Kind as [-> | ->]; intro Eq; [apply (Public init)|apply (Shared "direct")]; now symmetry.
    + destruct (exit_name _ _ _ Exit) as (s & -> & Fresh).
      destruct Kind as [-> | ->]; [discriminate|].
      unfold function_label. intro Same. repeat apply cancel_label in Same. congruence.
Qed.
