(** We classify all the labels in the executable
    part of a function. The proofs of instruction
    selection already show that each sequence
    contains instructions only. We use that result
    to rule out any extra label in its interior. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Labels Amd64LoopGuard
  Amd64EmitLinks Amd64EmitSequence Amd64EmitLayout Amd64EmitBlock Amd64EmitBlocks
  Amd64EmitExit Amd64EmitFailure Amd64EmitAgreement Amd64EmitNames Amd64EmitFrame
  Amd64EmitListing Amd64EmitFunction Amd64EmitSymbols Amd64Survives Amd64EmitHomes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma body_labels ls : Forall instruction_only ls -> symbolic_labels ls = [].
Proof.
  intro Body. induction Body as [|l ls Inst Body IH]; [reflexivity|].
  destruct l; try contradiction. exact IH.
Qed.

Lemma graph_labels P a cx pre fs post :
  runs_layout a (graph_code pre fs post) cx fs ->
  (forall part, In part fs -> P (frag_name part)) ->
  labels_obey P (flat_map fragment_code fs).
Proof.
  intros Run Names. specialize (Run _ (probe_links pre fs post)).
  apply labels_collect. intros part Here.
  destruct (chain_member _ _ _ _ _ _ _ Run Here) as (Empty & Body & _).
  unfold labels_obey, fragment_code. rewrite Empty, app_nil_r.
  cbn [label symbolic_labels]. rewrite (body_labels _ Body). constructor; [now apply Names|constructor].
Qed.

(** ## Recovering the owner

    Each label has an origin in the plan. Besides
    the entries and handlers a function can have a
    label for each block and additional labels in
    the code that implements a jump. *)

Lemma node_name rc gen pl init rows part :
  named_graph rc gen pl ->
  In part (function_nodes rc gen pl init rows) ->
  owns (cx_name (rc_cx rc)) (frag_name part).
Proof.
  intros Graph Here. unfold function_nodes in Here.
  rewrite !in_app_iff in Here. destruct Here as [Entry|[Body|Exit]].
  - destruct (entry_name _ _ _ _ Entry) as [_ [->| ->]].
    + apply OwnEntry.
    + exact (OwnLocal _ ".direct").
  - destruct (described _ _ _ Graph _ Body) as (eb & _ & [[-> _]|(index & tag & _ & -> & _)]).
    + apply OwnLocal.
    + apply OwnLocal.
  - destruct (exit_name _ _ _ Exit) as (tag & -> & _).
    exact (OwnLocal _ ("." ++ tag)%string).
Qed.

Lemma prefix_labels rc init P : labels_obey P (entry_prefix rc init).
Proof.
  unfold entry_prefix, linkage_globl.
  destruct (pl_linkage init) as [|s| |]; try constructor.
  destruct (String.eqb s "export"), (String.eqb s "weak"); constructor.
Qed.

Theorem listing_labels rc gen f pl rows a :
  let init := entry_plan f pl in
  let code := allocated_listing f pl rc in
  let owned := owns (cx_name (rc_cx rc)) in
  function_layout rc gen pl init -> active_frame a rc (root_count init) ->
  function_proofs a code rc gen pl init rows ->
  labels_obey owned (trailing_lines rc pl init) ->
  labels_obey owned code.
Proof.
  intros init code owned Layout Active Proved Trailing.
  pose proof (run_function _ _ _ _ _ _ _ Active Proved) as Run.
  unfold code in *. rewrite (function_listing rc gen f pl rows Layout) in Run |- *.
  unfold graph_code. apply labels_append. split; [apply prefix_labels|].
  apply labels_append. split; [|exact Trailing].
  exact (graph_labels _ _ _ _ _ _ Run (fun part => node_name rc gen pl init rows part
    (label_origins _ _ _ _ Layout))).
Qed.


(** ## The lines after the exits

    The origin records and cold paths also define
    labels. No path from the fast entry reaches
    these lines, but they precede the next function
    and can affect label lookup there. *)

Lemma origin_labels cx init kinds :
  labels_obey (owns (cx_name cx)) (origins cx init kinds).
Proof.
  unfold origins. cbn zeta. rewrite !labels_append.
  split; [constructor; [exact (OwnLocal _ ".name")|constructor]|].
  split.
  - unfold labels_obey, function_origin. cbn [label long zero quad_sym quad_int symbolic_labels].
    constructor; [exact (OwnLocal _ ".forigin_c")|].
    constructor; [exact (OwnLocal _ ".origin_c")|constructor].
  - split.
    + unfold labels_obey, function_origin. cbn [label long zero quad_sym quad_int symbolic_labels].
      constructor; [exact (OwnLocal _ ".forigin_n")|].
      constructor; [exact (OwnLocal _ ".origin_n")|constructor].
    + apply labels_collect. intros k _.
      constructor; [exact (OwnLocal _ (".chk." ++ kind_text k)%string)|constructor].
Qed.

Lemma panic_labels rc bs :
  labels_obey (owns (cx_name (rc_cx rc))) (runreachable_block rc bs).
Proof.
  unfold runreachable_block. destruct (has_unreachable bs); [|constructor].
  cbn zeta. rewrite !labels_append. split; [constructor; [apply own_special|constructor]|].
  split; [|constructor]. unfold rpanic_link, slot_load, with_slot.
  destruct (rc_framed rc); [constructor|]. cbn zeta. destruct (slot _ _); constructor.
Qed.

Lemma tail_labels rc pl init :
  labels_obey (owns (cx_name (rc_cx rc)))
    (EmitObject.function_object_lines (rc_cx rc) init (fast_name rc init)) ->
  labels_obey (owns (cx_name (rc_cx rc))) (trailing_lines rc pl init).
Proof.
  intro Object. unfold trailing_lines. cbn zeta. rewrite !labels_append.
  split.
  - unfold not_function_block. destruct (has_dispatch _); [|constructor].
    constructor; [apply own_special|constructor].
  - split; [apply panic_labels|]. split; [constructor|]. split; [exact Object|].
    split; [apply origin_labels|].
    unfold unreachable_message. destruct (has_unreachable _); [|constructor].
    constructor; [exact (OwnLocal _ ".unreachable_msg")|constructor].
Qed.
