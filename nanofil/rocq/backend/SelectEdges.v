(** A branch may move [[phi]] operands and run a [[poll]] before
    it transfers control. We locate those lines inside the terminator
    and resolve each outgoing edge in the complete assembly listing. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Semantics.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout Emit Regs Located Amd64Labels
  Amd64Flow Amd64ProcedureLoop Amd64LoopGuard Amd64Survives Amd64StaticUsesLines
  Amd64AuditCompiler Amd64EmitSafety Amd64EmitListing SelectLayout.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** The validator checks the two arms independently, even when both
    arms lead to the same block. *)
Lemma target_exists md f b t : Validate.valid_func md f = true -> In b (fn_blocks f) ->
  In t (jump_targets (b_jump b)) ->
  exists n dst, nth_error (fn_blocks f) n = Some dst /\ b_label dst = edge_label t.
Proof.
  intros Valid Member Target.
  assert (Good : Validate.valid_jump f (Validate.temp_defs f) (b_jump b) = true).
  { unfold Validate.valid_func in Valid.
    destruct (fn_blocks f) as [|first bs] eqn:Blocks; [discriminate|].
    destruct (block_intervals (first::bs)); [|discriminate].
    apply andb_true_iff in Valid as [All _]. apply andb_true_iff in All as [_ All].
    apply forallb_forall with (x := b) in All; [|exact Member].
    unfold Validate.valid_block in All. apply andb_true_iff in All as [Check _].
    now apply andb_true_iff in Check as [_ Check]. }
  assert (Found : Validate.mem (edge_label t) (Validate.labels f) = true).
  { destruct (b_jump b); cbn [jump_targets] in Target; try contradiction.
    - destruct Target as [<-|[]]. exact Good.
    - cbn [Validate.valid_jump] in Good. repeat rewrite andb_true_iff in Good.
      destruct Good as [[_ A] B]. destruct Target as [<-|[<-|[]]]; assumption. }
  apply existsb_exists in Found as (l & InLabels & Eq). apply term_eqb_eq in Eq.
  apply in_map_iff in InLabels as (dst & Name & InBlocks).
  destruct (In_nth_error _ _ InBlocks) as [n At]. exists n, dst. split; [exact At|congruence].
Qed.

(** ## Where an edge ends

    A conditional jump can go straight to a block only if the edge
    needs no moves. Otherwise the moves precede an explicit jump or
    run right up to the next block label. *)

Definition edge_path (lines moves : list line) (dest : string) (next : bool) :=
  exists pre, (exists post, lines = pre ++ moves ++ ins0 "jmp" [sym dest] :: post) \/
    (next = true /\ lines = pre ++ moves) \/
    (moves = [] /\ exists c post, lines = pre ++ jump_if c dest ++ post).

Lemma prefix_path prefix lines moves dest next : edge_path lines moves dest next ->
  edge_path (prefix ++ lines) moves dest next.
Proof.
  intros (pre & [(post & ->)|[[N ->]|[M [c [post ->]]]]]); exists (prefix ++ pre).
  - left. exists post. now rewrite <- app_assoc.
  - right. left. split; [exact N|now rewrite <- app_assoc].
  - right. right. split; [exact M|]. exists c, post. now rewrite <- app_assoc.
Qed.

Lemma final_path moves dest (next : bool) :
  edge_path (if next then moves else moves ++ [ins0 "jmp" [sym dest]]) moves dest next.
Proof.
  exists []. destruct next.
  - right. left. now split.
  - left. now exists [].
Qed.

Lemma branch_paths rc from next c t f :
  let lines := rselected_branch rc c t f from next in
  edge_path lines (redge_moves rc from t "t") (block_label (rc_cx rc) (edge_label t)) (to_next t next) /\
  edge_path lines (redge_moves rc from f "f") (block_label (rc_cx rc) (edge_label f)) (to_next f next).
Proof.
  unfold rselected_branch. cbn zeta.
  destruct (redge_moves rc from t "t") as [|a xs], (redge_moves rc from f "f") as [|b ys].
  - destruct (to_next t next).
    + split.
      * eexists. right. left. split; [reflexivity|now rewrite app_nil_r].
      * exists []. right. right. split; [reflexivity|]. exists (negated c), []. now rewrite app_nil_r.
    + split.
      * exists []. right. right. split; [reflexivity|]. exists c. eexists. reflexivity.
      * apply prefix_path, final_path.
  - rewrite andb_false_r. split.
    + exists []. right. right. split; [reflexivity|]. exists c. eexists. reflexivity.
    + apply prefix_path, final_path.
  - rewrite andb_false_r. split.
    + apply prefix_path, final_path.
    + exists []. right. right. split; [reflexivity|]. exists (negated c). eexists. reflexivity.
  - rewrite andb_false_r. split.
    + eexists. left. eexists. reflexivity.
    + apply prefix_path, prefix_path, prefix_path, final_path.
Qed.

(** A poll uses a different local label on each arm. We keep the tags
    in target order so two edges to the same block remain distinct. *)
Definition tags (ts : list target) := match ts with
  | [_] => ["j"] | [_;_] => ["t";"f"] | _ => [] end.

Lemma jump_paths rc from next ej :
  Forall2 (fun t tag => edge_path (rejump_lines rc from next ej) (redge_moves rc from t tag)
    (block_label (rc_cx rc) (edge_label t)) (to_next t next))
    (ejump_targets ej) (tags (ejump_targets ej)).
Proof.
  destruct ej as [j|c k x y t f|d h o args c k y t f].
  - destruct j; try solve [constructor]. destruct j; try solve [constructor].
    + constructor; [|constructor]. apply final_path.
    + destruct (branch_paths rc from next Ne t1 t2) as [A B].
      constructor; [apply prefix_path; exact A|]. constructor; [apply prefix_path; exact B|constructor].
  - destruct (branch_paths rc from next c t f) as [A B].
    constructor; [apply prefix_path; exact A|]. constructor; [apply prefix_path; exact B|constructor].
  - destruct (branch_paths rc from next c t f) as [A B].
    constructor; [apply prefix_path, prefix_path; exact A|].
    constructor; [apply prefix_path, prefix_path; exact B|constructor].
Qed.

Section Terminators.
Context (outputs : list (list (list line))) (index : nat) (f : func) (pl : plan) (rc : rctx).
Hypothesis Listing : listing outputs index f pl rc.
Hypothesis Alignment : aligned_function f pl.

Definition jump_pc n b gs := List.length (before_block outputs index f pl rc n ++
  label (target_name rc b) :: group_lines rc b gs).

Definition following n := option_map eb_label (hd_error (skipn (S n) (allocated_blocks pl))).

(** The lines start at the first absorbed instruction, or at the jump
    itself if nothing fused. Returns and traps have no outgoing edges. *)
Theorem terminator n b eb gs : nth_error (fn_blocks f) n = Some b ->
  nth_error (allocated_blocks pl) n = Some eb -> aligned pl b eb gs ->
  let pc := jump_pc n b gs in
  let lines := jump_lines pl rc n b eb in
  position outputs index f pl rc (Exec (b_label b) (residual b gs) (b_jump b)) pc lines /\
  placed_at (output_lines outputs) pc lines /\
  Forall2 (fun t tag => edge_path lines (redge_moves rc (b_label b) t tag)
    (block_label (rc_cx rc) (edge_label t)) (to_next t (following n)))
    (jump_targets (b_jump b)) (tags (jump_targets (b_jump b))).
Proof.
  intros At Here Match pc lines.
  pose proof (executing outputs index f pl rc n b eb gs [] At Here) as Start.
  rewrite app_nil_r in Start. specialize (Start Match).
  split; [exact Start|]. split; [exact (position_lines _ _ _ _ _ Listing _ _ _ Start)|].
  destruct Match as (_ & _ & _ & _ & Targets & _). rewrite <- Targets. apply jump_paths.
Qed.

Theorem resolve_target md n b t pc : Validate.valid_func md f = true ->
  unique_labels (output_lines outputs) = true -> nth_error (fn_blocks f) n = Some b ->
  In t (jump_targets (b_jump b)) ->
  let dest := block_label (rc_cx rc) (edge_label t) in
  exists dst, label_pc (output_lines outputs) dest = Some dst /\
    next_pc (output_lines outputs) pc (Some dest) = Some dst /\
    position outputs index f pl rc (Enter (edge_label t) (Some (b_label b))) dst [].
Proof.
  intros Valid Unique At Target dest.
  destruct (target_exists _ _ _ _ Valid (nth_error_In _ _ At) Target) as (m & d & Here & Name).
  unfold dest. rewrite <- Name. eexists.
  exact (resolve_block _ _ _ _ _ Listing Alignment m d (Some (b_label b)) pc Unique Here).
Qed.

(** An omitted jump reaches the label itself. Processing that label
    advances the counter to the same line as an explicit jump. *)
Theorem fallthrough n b eb gs t : unique_labels (output_lines outputs) = true ->
  nth_error (allocated_blocks pl) n = Some eb -> aligned pl b eb gs ->
  to_next t (following n) = true ->
  let pc := jump_pc n b gs + List.length (jump_lines pl rc n b eb) in
  let dest := block_label (rc_cx rc) (edge_label t) in
  nth_error (output_lines outputs) pc = Some (label dest) /\
  label_pc (output_lines outputs) dest = Some (S pc).
Proof.
  intros Unique Here (Name & _ & _ & Body & _) Next pc dest.
  destruct Listing as [tail File]. unfold following in Next.
  rewrite (body_split _ _ _ _ Here), block_contents, <- Name, Body in File.
  unfold pc, jump_pc, before_block, jump_lines, group_lines, target_name, dest.
  destruct (skipn (S n) (allocated_blocks pl)) as [|d ds]; [discriminate|].
  cbn [to_next hd_error option_map] in Next. apply term_eqb_eq in Next. rewrite Next.
  rewrite emitted_cons, block_contents in File.
  rewrite <- length_app. set (l := block_label (rc_cx rc) (eb_label d)) in *.
  match goal with
  | |- nth_error _ (List.length ?pre) = _ /\ _ =>
    assert (Parts : exists post, output_lines outputs = pre ++ label l :: post)
      by (eexists; rewrite File, <- !app_assoc; cbn [app]; rewrite <- !app_assoc; reflexivity)
  end.
  destruct Parts as [post Parts]. split.
  - rewrite Parts, nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - exact (label_pc_at _ _ _ _ Unique Parts).
Qed.
End Terminators.
