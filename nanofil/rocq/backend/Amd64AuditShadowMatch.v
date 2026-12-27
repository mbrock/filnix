(** We recognize the metadata instructions in an ordinary
    pointer load directly in the procedure. The audit can
    therefore check a visit to the shadow array or a [[box]]
    without recovering a function context or a block name.

    The jump targets can have any names. A machine that
    reaches either read must have fallen through each
    earlier branch in the sequence. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64LoopAttempt
  Amd64LoopPointerPath Amd64LoopPointerLoad Amd64PointerReadAttemptState
  Amd64PointerReadAttemptStep Amd64PointerReadAttemptEntry Amd64PointerReadAttempt
  Amd64AuditLines Amd64AuditWorld Amd64AuditClaims Amd64AuditShadowSpan
  Amd64AuditShadowLayout Amd64AuditShadowAttempt.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Comparing the prefix

    The comparison starts at the read of the [[aux]] field
    and ends at the instruction under examination. The
    array read needs a shorter prefix than the box read. *)

Definition metadata_lines empty done :=
  aux_of_lower ++
  [ins0 "jz" [sym empty];
   ins "mov" "q" [reg "rax"; reg "rsi"];
   ins "sub" "q" [reg "rcx"; reg "rsi"];
   read_instruction ArrayPart;
   ins "test" "b" [imm 1; reg "sil"];
   ins0 "jz" [sym done];
   ins "and" "q" [imm (-2); reg "rsi"];
   read_instruction BoxPart].

Definition branch_name code pc :=
  match nth_error code pc with
  | Some (Ins _ _ [OSym (ELit (LSym name))]) => name
  | _ => ""
  end.

Definition metadata_matches code pc part :=
  match part with
  | ArrayPart | BoxPart =>
      let d := read_offset part in
      let first := pc - d in
      let empty := branch_name code (first+3) in
      let done := branch_name code (first+8) in
      (d <=? pc) && instructions_at code first (firstn (S d) (metadata_lines empty done))
  | _ => false
  end.

Lemma metadata_matches_spec code pc part :
  metadata_matches code pc part = true ->
  metadata_part part /\
  exists first empty done,
    pc = first + read_offset part /\
    placed_at code first (firstn (S (read_offset part)) (metadata_lines empty done)).
Proof.
  destruct part; try discriminate;
    cbn [metadata_matches]; rewrite andb_true_iff, Nat.leb_le, instructions_at_spec;
    intros (Enough & Here).
  - split; [now left|]. eexists _,_,_. split; [|exact Here]. lia.
  - split; [now right|]. eexists _,_,_. split; [|exact Here]. lia.
Qed.

Theorem metadata_emitted code first cx b index part :
  metadata_part part -> placed_at code first (read_region cx b index) ->
  metadata_matches code (first + read_offset part) part = true.
Proof.
  intros Kind Here.
  pose proof (Here 3 (ins0 "jz" [sym (local_label cx b index "nolower")]) eq_refl) as Empty.
  pose proof (Here 8 (ins0 "jz" [sym (local_label cx b index "have")]) eq_refl) as Done.
  destruct Kind as [->| ->]; cbn [metadata_matches];
    rewrite andb_true_iff, Nat.leb_le, instructions_at_spec;
    split; [lia| |lia|]; unfold branch_name; rewrite Nat.add_sub, Empty, Done;
    intros i l Line; rewrite nth_error_firstn in Line;
    destruct (i <? _) eqn:Range; [|discriminate| |discriminate];
    apply Nat.ltb_lt in Range; cbn [read_offset] in Range;
    apply Here; destruct i as [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]];
    first [exact Line|lia].
Qed.

(** ## Changing the label names

    The earlier proof of the pointer lookup uses the
    emitter's label names to describe the two branches.
    We can reuse its instruction semantics here. A branch
    that falls through gives the same state for any target. *)

Local Lemma fallthrough rt h from to v t :
  procedure_step rt h (ins0 "jz" [sym from]) v = Some (Continue None,t) ->
  procedure_step rt h (ins0 "jz" [sym to]) v = Some (Continue None,t).
Proof.
  intro Step. injection Step as Choice <-.
  change ((if flags v ZF then Some from else None) = None) in Choice.
  change (Some (Continue (if flags v ZF then Some to else None),v) =
          Some (Continue None,v)).
  destruct (flags v ZF); [discriminate|reflexivity].
Qed.

Local Lemma canonical_metadata rt h empty done cx b index i l v t :
  nth_error (metadata_lines empty done) i = Some l ->
  procedure_step rt h l v = Some (Continue None,t) ->
  exists canonical,
    nth_error (shadow_prefix cx b index) i = Some canonical /\
    procedure_step rt h canonical v = Some (Continue None,t).
Proof.
  intros Line Step. destruct i as [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]];
    try (destruct i; discriminate);
    injection Line as <-; eexists; (split; [reflexivity|]).
  all: first [exact Step|eapply fallthrough; exact Step].
Qed.

Local Lemma metadata_instruction empty done i :
  i <= 10 ->
  exists op suffix args, nth_error (metadata_lines empty done) i = Some (Ins op suffix args).
Proof.
  intro Small. destruct i as [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]; try lia.
  all: eexists _,_,_; reflexivity.
Qed.

Local Lemma metadata_next rt h empty done i l u v t :
  nth_error (metadata_lines empty done) i = Some l ->
  procedure_step rt h l v = Some (Continue None,t) ->
  load_input v = load_input u -> read_stage i u v ->
  load_input t = load_input u /\ read_stage (S i) u t.
Proof.
  intros Line Step Same Stage.
  pose (cx := mkCtx "" nm_empty nm_empty 0 0 nm_empty).
  destruct (canonical_metadata _ _ _ _ cx (TAtom "") "" _ _ _ _ Line Step)
    as (canonical & At & Run).
  split.
  - pose proof (lookup_keeps cx (TAtom "") "") as Keeps.
    rewrite Forall_forall in Keeps.
    rewrite (Keeps _ (nth_error_In _ _ At) _ _ _ _ _ Run). exact Same.
  - exact (read_stage_step _ _ _ _ _ _ _ _ _ _ _ _ At Run eq_refl Same Stage).
Qed.

(** ## Every arrival at the read

    We follow predecessors back to the read of the
    header. Each predecessor is an instruction, so the
    machine could only have advanced by one line. The
    induction reconstructs the inputs and the branch
    outcomes on that particular visit. *)

Local Lemma metadata_linear rt hs entry code s first empty done d n v :
  d <= 10 ->
  (forall i l, i < d -> nth_error (metadata_lines empty done) i = Some l ->
     nth_error code (first+i) = Some l) ->
  arrives rt hs entry code s n (first+d) v ->
  exists u, load_input v = load_input u /\ read_stage d u v.
Proof.
  revert n v. induction d as [|i IH]; intros n v Small Here Seen.
  - exists v. split; [reflexivity|exact I].
  - destruct (metadata_instruction empty done i ltac:(lia)) as (op & suffix & args & Line).
    pose proof (Here i _ ltac:(lia) Line) as At.
    rewrite Nat.add_succ_r in Seen.
    destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Seen At)
      as (k & t & _ & Prior & Step).
    destruct (IH k t ltac:(lia) ltac:(intros j l Bound; apply Here; lia) Prior)
      as (u & Same & Stage).
    exists u. exact (metadata_next _ _ _ _ _ _ _ _ _ Line Step Same Stage).
Qed.

Lemma metadata_match_line code pc part :
  metadata_matches code pc part = true ->
  nth_error code pc = Some (read_instruction part).
Proof.
  intro Match. destruct (metadata_matches_spec _ _ _ Match)
    as (Kind & first & empty & done & -> & Here).
  apply Here. destruct Kind as [->| ->]; reflexivity.
Qed.

Lemma metadata_arrival rt hs entry code s n pc v part :
  metadata_matches code pc part = true ->
  arrives rt hs entry code s n pc v ->
  exists u, load_input v = load_input u /\ read_path part u v /\
    read_operand part v = read_target part u.
Proof.
  intros Match Seen. destruct (metadata_matches_spec _ _ _ Match)
    as (Kind & first & empty & done & -> & Here).
  assert (Range : read_offset part <= 10) by (destruct Kind as [->| ->]; cbn; lia).
  assert (Prefix : forall i l, i < read_offset part ->
      nth_error (metadata_lines empty done) i = Some l -> nth_error code (first+i) = Some l).
  { intros i l Bound Line. apply Here.
    now rewrite nth_error_firstn, (proj2 (Nat.ltb_lt i (S (read_offset part))) ltac:(lia)). }
  destruct (metadata_linear _ _ _ _ _ _ _ _ _ _ _ Range Prefix Seen) as (u & Same & Stage).
  exists u. split; [exact Same|]. split; [|exact (read_operand_exact _ _ _ Same Stage)].
  destruct Kind as [->| ->]; exact (proj1 Stage).
Qed.

Theorem metadata_match_sound rt hs entry code s n pc v a w storage k part l :
  well_placed a w -> shadow_layout a w storage ->
  holds_all a w k v -> shadow_intact w storage v ->
  shadow_ready k = true -> metadata_matches code pc part = true ->
  arrives rt hs entry code s n pc v -> nth_error code pc = Some l ->
  metadata_attempt rt (hs n pc) a w storage part l v.
Proof.
  intros Layout Metadata Known Stable Ready Match Seen At.
  rewrite (metadata_match_line _ _ _ Match) in At. injection At as <-.
  destruct (metadata_arrival _ _ _ _ _ _ _ _ _ Match Seen) as (u & Input & Path & Target).
  exact (authorize_metadata _ _ _ _ _ _ _ _ _ Layout Metadata Known Stable Ready
           (proj1 (metadata_matches_spec _ _ _ Match)) Input Path Target).
Qed.
