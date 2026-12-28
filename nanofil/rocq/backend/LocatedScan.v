(** The allocator walks a block backwards. At each instruction it
    removes the results from the live set, then adds the operands.
    We keep the intermediate set because a helper can run between
    these two operations. The proof records what the checker saw
    without requiring earlier compiler passes to use its numbering. *)

From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Regs RegsProof Amd64Survives Amd64StaticUsesLines
  Amd64AllocatedCollision Amd64EmitEdges Amd64EmitAllocation Located LocatedAllocation LocatedLive LocatedCuts
  LocatedEdges LocatedGraph.
Import ListNotations.
Local Open Scope list_scope.

Record event := Event {
  reads_name : name -> Prop;
  results : list name;
  helper : rcall
}.
Definition selected_event e := Event (fun n => In n (einst_uses e)) (einst_defs e) (einst_call e).
Definition source_event i := Event (uses i) (outputs_of i) (inst_call i).
Definition frontier := name -> nat -> Prop.
Definition numbers (ts : list nat) : frontier := fun _ t => In t ts.

Section Scan.
Context (pm : placement) (tm : nmap nat) (rm : ZMap.t hreg) (bs : list rblock)
  (ins outs : ZMap.t (list nat)).

(** A frontier may overestimate demand. Only names with a register
    home have to appear in the checker's sets. *)
Definition includes (before after : frontier) := forall n t, placed_number pm tm n t ->
  after n t -> before n t.
Record crosses e (before after : frontier) : Prop := {
  carries : forall n t, placed_number pm tm n t ->
    (reads_name e n \/ after n t /\ ~ In n (results e)) -> before n t;
  saved : forall n t, placed_number pm tm n t ->
    (helper e = RCallDuringReads /\ reads_name e n \/
     helper e <> RCallNone /\ after n t /\ ~ In n (results e)) -> saved_at rm bs ins outs t;
  paired : forall n t d u, placed_number pm tm n t -> placed_number pm tm d u ->
    after n t -> ~ In n (results e) -> In d (results e) -> paired_at rm bs outs t u
}.
Fixpoint scan (es : list event) (before after : frontier) : Prop :=
  match es with
  | [] => includes before after
  | e :: rest => exists mid, crosses e before mid /\ scan rest mid after
  end.

Lemma scan_source xs before last : scan (map source_event xs) before last ->
  forall n t, placed_number pm tm n t -> demand xs (last n t) n -> before n t.
Proof.
  revert before. induction xs as [|i xs IH]; intros before Run n t N Need.
  - exact (Run _ _ N Need).
  - destruct Run as (mid & [Carry _ _] & Tail). apply (Carry _ _ N).
    destruct Need as [Read|[Next Old]]; [now left|right; split; [eapply IH; eauto|exact Old]].
Qed.

Lemma scan_suffix pre i rest before last : scan (map source_event (pre ++ i :: rest)) before last ->
  exists at_i mid, crosses (source_event i) at_i mid /\ scan (map source_event rest) mid last.
Proof.
  revert before. induction pre as [|j pre IH]; intros before (mid & Step & Tail); eauto.
Qed.

Lemma scanned_body b rb start :
  scan (map source_event (b_insts b)) (numbers start)
    (fun n t => In n (jump_uses (b_jump b)) \/ In t (nset_at (rb_idx rb) outs)) ->
  body_checks pm tm rm bs ins outs b rb start.
Proof.
  intro Run. constructor.
  - exact (scan_source _ _ _ Run).
  - intros pre i rest n t Eq N last Need. rewrite Eq in Run.
    destruct (scan_suffix _ _ _ _ _ Run) as (at_i & mid & [_ Save _] & Tail).
    apply (Save _ _ N). destruct Need as [[Call [Read|[Next Old]]]|[Call [Next Old]]].
    + left. auto.
    + right. split; [cbn [source_event helper]; congruence|]. split; [exact (scan_source _ _ _ Tail _ _ N Next)|exact Old].
    + right. split; [exact Call|]. split; [exact (scan_source _ _ _ Tail _ _ N Next)|exact Old].
  - intros pre i rest n t d u Eq N D Need Old Def. rewrite Eq in Run.
    destruct (scan_suffix _ _ _ _ _ Run) as (at_i & mid & [_ _ Pair] & Tail).
    exact (Pair _ _ _ _ N D (scan_source _ _ _ Tail _ _ N Need) Old Def).
Qed.

Context (Inj : injective_numbers tm)
  (Mapped : forall n t, placed_number pm tm n t -> zmap_find_nat t rm <> None).

Lemma mapped_names ns n t : placed_number pm tm n t ->
  (In t (mapped rm (names_to_tids tm ns)) <-> In n ns).
Proof.
  intro N. unfold mapped. rewrite (proj2 (nset_of_list_spec _) t), filter_keep_dom_iff, numbered_names.
  split.
  - intros [(d & D & T) _]. now rewrite (Inj _ _ _ (proj1 N) T).
  - intro I. split; [exists n; exact (conj I (proj1 N))|exact (Mapped _ _ N)].
Qed.

(** The checker tests writes before removing their destinations.
    For a helper that can run during a read, it tests the operands
    as well as the values that survive the instruction. *)
Lemma selected_crosses e live before :
  cut rm bs outs (number_site tm e) live -> pts_wf O live ->
  check_rinsts_rev rm (Some (rm_dom_map rm)) [number_site tm e] live = Some before ->
  pts_wf O before /\ crosses (selected_event e) (numbers before) (numbers live).
Proof.
  intros Cut W Run. cbn [check_rinsts_rev] in Run.
  destruct (negb (no_dup_hregs _ _)) in Run; [discriminate|].
  destruct (negb _) in Run; [discriminate|]. destruct (negb _) in Run; [discriminate|].
  injection Run as <-.
  set (ds := mapped rm (names_to_tids tm (einst_defs e))).
  set (us := mapped rm (names_to_tids tm (einst_uses e))).
  assert (D : pts_wf O ds) by apply nset_of_list_spec.
  assert (U : pts_wf O us) by apply nset_of_list_spec.
  destruct (nset_sub_spec live ds W D) as [M Mid].
  destruct (nset_union_spec _ _ M U) as [B Before].
  assert (Keep : forall n t, placed_number pm tm n t -> In t live -> ~ In n (einst_defs e) ->
    In t (nset_sub live ds)).
  { intros n t N Next Old. apply Mid. split; [exact Next|]. unfold ds. now rewrite (mapped_names _ _ _ N). }
  split; [exact B|]. constructor.
  - intros n t N [Read|[Next Old]].
    + apply Before. right. now apply (mapped_names _ _ _ N).
    + apply Before. left. exact (Keep _ _ N Next Old).
  - intros n t N [[Call Read]|[Call [Next Old]]].
    + exists (nset_union (nset_sub live ds) us). split; [exact (during_reads _ _ _ _ _ _ Cut Call)|].
      apply Before. right. now apply (mapped_names _ _ _ N).
    + pose proof (Keep _ _ N Next Old) as I. destruct (helper (selected_event e)) eqn:C; [contradiction| |].
      * exists (nset_sub live ds). exact (conj (after_reads _ _ _ _ _ _ Cut C) I).
      * exists (nset_union (nset_sub live ds) us). split; [exact (during_reads _ _ _ _ _ _ Cut C)|].
        apply Before. now left.
  - intros n t d u N Dest Next Old Def. exists (nset_union live ds).
    split; [exact (result_cut _ _ _ _ _ Cut)|]. split; apply (proj2 (nset_union_spec _ _ W D)).
    + now left.
    + right. now apply (mapped_names _ _ _ Dest).
Qed.

(** We split the backwards run just before it checks the first
    remaining instruction. The prefix identifies this occurrence
    even if another instruction has the same operands and results. *)
Theorem selected_scan rb es j start : In rb bs ->
  rb_insts rb = map (number_site tm) es ->
  rb_jump_uses rb = names_to_tids tm (ejump_uses j) ->
  pts_wf O (nset_at (rb_idx rb) outs) ->
  check_rinsts_rev rm (Some (rm_dom_map rm)) (rev' (rb_insts rb)) (finish rm outs rb) = Some start ->
  scan (map selected_event es) (numbers start)
    (fun n t => In n (ejump_uses j) \/ In t (nset_at (rb_idx rb) outs)).
Proof.
  intros B Body Jump W Run.
  assert (F : pts_wf O (finish rm outs rb)).
  { apply nset_union_spec; [exact W|apply nset_of_list_spec]. }
  assert (Exit : includes (numbers (finish rm outs rb))
    (fun n t => In n (ejump_uses j) \/ In t (nset_at (rb_idx rb) outs))).
  { intros n t N [Read|Out]; unfold numbers, finish; rewrite Jump.
    - apply Amd64Survives.union_keeps_uses. now apply (mapped_names _ _ _ N).
    - now apply Amd64AllocatedCollision.union_keeps_live. }
  unfold rev' in Run. rewrite <- rev_alt, Body in Run.
  assert (Path : exists prefix, rev' (rb_insts rb) = rev (map (number_site tm) es) ++ prefix).
  { exists []. unfold rev'. now rewrite <- rev_alt, Body, app_nil_r. }
  clear Body. enough (pts_wf O start /\ scan (map selected_event es) (numbers start)
    (fun n t => In n (ejump_uses j) \/ In t (nset_at (rb_idx rb) outs))) by tauto.
  revert start Run Path. induction es as [|e es IH]; intros start Run (prefix & Path).
  - injection Run as <-. exact (conj F Exit).
  - cbn [map rev] in Path, Run. rewrite <- app_assoc in Path.
    destruct (check_rinsts_rev_app_some _ _ _ _ _ _ Run) as (mid & Tail & Step).
    destruct (IH _ Tail (ex_intro _ _ Path)) as [M Rest].
    assert (Cut : cut rm bs outs (number_site tm e) mid).
    { exists rb, (rev (map (number_site tm) es)), prefix. auto. }
    destruct (selected_crosses _ _ _ Cut M Step) as [S Cross].
    split; [exact S|]. exists (numbers mid). auto.
Qed.
End Scan.

(** ## The contract for instruction selection

    Each pass can change how many instructions a block contains.
    It must let us reconstruct a scan of the original body with
    the same incoming demand and the same live values at the exit.
    The jump itself may acquire new operands. *)

Definition transfers pm b eb := forall tm rm bs ins outs before exit,
  scan pm tm rm bs ins outs (map selected_event (eb_insts eb)) before
    (fun n t => In n (ejump_uses (eb_jump eb)) \/ In t exit) ->
  scan pm tm rm bs ins outs (map source_event (b_insts b)) before
    (fun n t => In n (jump_uses (b_jump b)) \/ In t exit).

Definition transfer_statement md := forall f pl rc,
  In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc ->
  Forall2 (fun b eb => eb_label eb = b_label b /\ eb_phis eb = b_phis b /\
    ejump_targets (eb_jump eb) = jump_targets (b_jump b) /\
    transfers (allocated_placement f pl rc) b eb) (fn_blocks f) (allocated_blocks pl).

Theorem blocks_from_transfer md : valid md = Some true -> transfer_statement md -> blocks_statement md.
Proof.
  intros V Transfer f pl rc tm rm ins outs extra M Lower C A Sets (t & Reg) b I.
  destruct (zmap_find_nat t rm) as [r|] eqn:R; [|contradiction].
  destruct (checked_assignment _ _ _ _ _ _ A R) as (is' & os & x & S & Pass).
  rewrite Sets in S. injection S as <- <- <-.
  rewrite (sets_function rm) in Sets.
  pose proof (validated_numbering _ _ _ _ tm V M Lower) as W.
  destruct (rblock_liveness_sound _ _ _ _ _ (proj1 W) Sets) as (_ & Out & _).
  pose proof (Transfer _ _ _ M Lower C) as Pairs.
  assert (Labels : map eb_label (allocated_blocks pl) = map b_label (fn_blocks f)).
  { clear -Pairs. induction Pairs as [|a e xs ys [L _] _ IH]; [reflexivity|]. cbn [map]. now rewrite L, IH. }
  destruct (facts _ _ V M) as (first & rest & _ & _ & Unique & _). rewrite <- Labels in Unique.
  assert (Pick : forall (Rel : block -> eblock -> Prop) xs ys, Forall2 Rel xs ys ->
    In b xs -> exists eb, In eb ys /\ Rel b eb).
  { intros Rel xs ys H. induction H as [|a e xs ys Head Tail IH]; [contradiction|].
    intros [<-|Next].
    - exists e. split; [now left|exact Head].
    - destruct (IH Next) as (eb & E & X). exists eb. split; [now right|exact X]. }
  destruct (Pick _ _ _ Pairs I) as (eb & E & L & P & J & Steps).
  destruct (index_block _ tm _ Unique E) as [rb [B Label Body Phis Jump Targets]].
  destruct (check_rblocks_in _ _ _ _ _ _ _ Pass B) as (start & _ & Run & _).
  exists rb, start. rewrite L in Label. rewrite P in Phis. rewrite J in Targets.
  constructor; try assumption.
  apply scanned_body, Steps. exact (selected_scan _ _ _ _ _ _ (proj1 (temporary_numbers _ _ _ _ A))
    (mapped_number _ _ _ _ _ _ C A) _ _ _ _ B Body Jump (Out _) Run).
Qed.
