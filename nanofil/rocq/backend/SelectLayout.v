(** A machine jump counts lines from the start of the assembly file.
    The IR instead names a block and the instructions still to execute.
    We count the preceding module pieces, the prologue and the blocks
    that the register allocator emitted before the current instruction. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics.
From Backend Require Import Asm Plan Fuse Abi Layout Emit Regs Located
  Amd64Labels Amd64Flow Amd64ProcedureLoop Amd64LoopGuard Amd64Compiled
  Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64EmitSafety Amd64EmitListing Amd64EmitAllocation LocatedBranch.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** A function may follow data or other functions. We count their lines
    after flattening both levels of the compiler's output. *)
Definition head outputs index f pl rc :=
  output_lines (firstn index outputs) ++ allocated_head f pl rc.

Definition listing outputs index f pl rc := exists tail,
  output_lines outputs = head outputs index f pl rc ++
    reblocks_lines_acc rc (allocated_blocks pl) [] ++ tail.

Theorem emitted_listing md outputs index f :
  force_pieces (module_code_allocated md) = Some outputs ->
  nth_error md index = Some (IFunc f) -> setjmp_func f = false ->
  exists pl rc, lower_function (module_symbols md) f = Some pl /\
    allocated_context (module_symbols md) f pl = Some rc /\ listing outputs index f pl rc.
Proof.
  intros Built At Plain.
  destruct (function_piece _ _ _ _ Built At Plain) as (pl & ls & Lower & Emit & Piece).
  destruct (allocated_body_at _ _ _ _ Emit) as (rc & tail & Context & _ & Lines).
  exists pl, rc. split; [exact Lower|]. split; [exact Context|].
  destruct (nth_error_split _ _ Piece) as (pre & post & -> & Len).
  exists (tail ++ output_lines post). unfold head, output_lines.
  rewrite <- Len, firstn_app, firstn_all, Nat.sub_diag. cbn [firstn].
  rewrite app_nil_r, !concat_app. cbn [List.concat].
  rewrite Lines, !concat_app. cbn [List.concat]. now rewrite app_nil_r, <- !app_assoc.
Qed.

(** The last jump of an earlier block can disappear when its destination
    comes next. We give [preceding_blocks] the whole list for that reason. *)
Lemma body_split rc n blocks eb : nth_error blocks n = Some eb ->
  reblocks_lines_acc rc blocks [] = preceding_blocks rc n blocks ++
    emitted_block rc eb (skipn (S n) blocks) ++ reblocks_lines_acc rc (skipn (S n) blocks) [].
Proof.
  revert blocks. induction n as [|n IH]; intros [|b bs] At; try discriminate.
  - injection At as <-. apply emitted_cons.
  - rewrite emitted_cons, (IH bs At). cbn [preceding_blocks skipn]. now rewrite app_assoc.
Qed.

(** ## Matching the two instruction lists

    Preparation removes source locations before the compiler pairs a
    [[check]] with an access. We first partition the prepared instructions
    and then put the locations back into the original source intervals. *)

Inductive covers {A : Type} (R : list inst -> A -> Prop) : list inst -> list A -> Prop :=
| empty_cover : covers R [] []
| add_chunk xs y rest ys : R xs y -> covers R rest ys -> covers R (xs ++ rest) (y :: ys).

(** The proof table lets a lone access reuse an earlier check. When the
    compiler takes the following instruction too, both belong to the same
    interval. The ABI keeps its whole action list in one plan instruction,
    even when that list is empty. *)
Inductive fusion : list inst -> finst -> Prop :=
| fused single pr i rest fi take : fused_step single pr i rest = Some (fi,take) ->
    fusion (i :: (if take then firstn 1 rest else [])) fi.

Definition planned xs p := exists fi sy payload reads,
  fusion xs fi /\ lower_inst sy payload reads fi = Some p.

Inductive selected_chunk : list inst -> einst -> Prop :=
| ordinary xs i p : planned xs p -> selected_chunk xs (EPlain i p)
| flight xs ys reads i p q e : planned xs p -> planned ys q ->
    try_fuse_flight reads i p (i+1) q = Some e -> selected_chunk (xs ++ ys) e.

Lemma fusion_chunks single ins pr acc fis : fused_insts single ins pr acc = Some fis ->
  exists code, fis = rev acc ++ code /\ covers fusion ins code.
Proof.
  remember (List.length ins) as fuel. assert (Bound : List.length ins <= fuel) by lia.
  clear Heqfuel. revert ins pr acc Bound.
  induction fuel as [|fuel IH]; intros [|i rest] pr acc Bound Done;
    cbn [List.length] in Bound; try lia.
  1,2: injection Done as <-; exists []; unfold rev'; rewrite <- rev_alt, app_nil_r; split;
    [reflexivity|constructor].
  cbn [fused_insts] in Done.
  destruct (fused_step _ _ _ _) as [[fi take]|] eqn:Step in Done; [|discriminate].
  pose proof (fused _ _ _ _ _ _ Step) as Chunk.
  destruct take, rest as [|j tail]; cbn [firstn fst snd] in Done, Chunk.
  all: apply IH in Done as (code & E & C); [|cbn [List.length] in *; lia].
  all: exists (fi::code); split; [rewrite E; cbn [rev]; now rewrite <- app_assoc|];
    exact (add_chunk _ _ _ _ _ Chunk C).
Qed.

Lemma abi_chunks sy payload reads xs fis pis : covers fusion xs fis ->
  all_some (lower_inst sy payload reads) fis = Some pis -> covers planned xs pis.
Proof.
  intro C. revert pis. induction C as [|chunk fi rest fs F C IH]; intros pis Done.
  - injection Done as <-. constructor.
  - cbn [all_some] in Done. destruct (lower_inst _ _ _ _) as [p|] eqn:P; [|discriminate].
    destruct (all_some _ _) as [ps|]; [|discriminate]. injection Done as <-.
    constructor; [exists fi, sy, payload, reads; now split|now apply IH].
Qed.

(** A [[flight]] can absorb the next access. We join their source
    intervals before looking at the instructions the branch absorbs. *)
Lemma flight_chunks reads xs pis idx acc : covers planned xs pis ->
  exists es, build_einsts_rev reads idx pis acc = rev es ++ acc /\ covers selected_chunk xs es.
Proof.
  revert xs pis idx acc. fix IH 5. intros xs pis idx acc C.
  destruct C as [|chunk p rest ps P C].
  - exists []. split; [reflexivity|constructor].
  - pose proof (IH _ _ (idx+1)%Z (EPlain idx p::acc) C) as Keep.
    destruct C as [|next q tail qs Q T].
    + exists [EPlain idx p]. split; [reflexivity|]. constructor; [now constructor|constructor].
    + cbn [build_einsts_rev]. destruct (try_fuse_flight _ _ _ _ _) as [e|] eqn:Fuse.
      * destruct (IH _ _ (idx+2)%Z (e::acc) T) as (es & E & S).
        exists (e::es). split; [rewrite E; cbn [rev]; now rewrite <- app_assoc|].
        rewrite app_assoc. constructor; [exact (flight _ _ _ _ _ _ _ P Q Fuse)|exact S].
      * destruct Keep as (es & E & S).
        exists (EPlain idx p::es). split; [cbn [rev]; rewrite <- app_assoc; exact E|].
        constructor; [now constructor|exact S].
Qed.

Record group := Group { source : list inst; chosen : list einst }.

Definition interval g := covers selected_chunk (prepared_insts (source g)) (chosen g).

(** Concrete examples can check a pair by evaluating the two passes. *)
Lemma pair i j idx p :
  match prepared_insts [i;j] with
  | [x;y] => match fused_step nm_empty proofs_empty x [y] with
             | Some (fi,true) => lower_inst (module_symbols []) [] nm_empty fi
             | _ => None end
  | _ => None end = Some p -> interval (Group [i;j] [EPlain idx p]).
Proof.
  unfold interval. cbn [source chosen].
  destruct (prepared_insts _) as [|x [|y [|z zs]]]; try discriminate.
  destruct (fused_step _ _ _ _) as [[fi [|]]|] eqn:F; try discriminate. intro L.
  apply (add_chunk _ [x;y] _ [] []); [|constructor]. constructor.
  exists fi, (module_symbols []), [], nm_empty. split; [exact (fused _ _ _ _ _ _ F)|exact L].
Qed.

Lemma prepared_split ins xs ys : prepared_insts ins = xs ++ ys ->
  exists pre post, ins = pre ++ post /\ prepared_insts pre = xs /\ prepared_insts post = ys.
Proof.
  revert xs. induction ins as [|i ins IH]; intros [|x xs] Eq.
  1,3: exists []; eexists; split; [reflexivity|split; [reflexivity|exact Eq]].
  - discriminate.
  - assert (Cons : forall tail, prepared_insts (i::tail) = prepared_insts [i] ++ prepared_insts tail)
      by (intro tail; destruct i; reflexivity).
    rewrite Cons in Eq.
    assert (One : prepared_insts [i] = [] \/ prepared_insts [i] = [prepared_check i])
      by (destruct i; auto).
    destruct One as [E|E]; rewrite E in Eq.
    + destruct (IH _ Eq) as (pre & post & -> & A & B).
      exists (i::pre), post. split; [reflexivity|]. split; [|exact B].
      now rewrite Cons, E, A.
    + injection Eq as X T. destruct (IH _ T) as (pre & post & -> & A & B).
      exists (i::pre), post. split; [reflexivity|]. split; [|exact B].
      now rewrite Cons, E, A, X.
Qed.

(** The prefix ends just before the source instructions that the
    terminator consumes. Trailing locations stay with the terminator. *)
Lemma restore_groups es ins hidden : covers selected_chunk (prepared_insts ins) (es ++ hidden) ->
  exists gs tail, ins = flat_map source gs ++ tail /\ es = flat_map chosen gs /\
    Forall interval gs /\ covers selected_chunk (prepared_insts tail) hidden.
Proof.
  revert ins. induction es as [|e es IH]; intros ins C.
  - exists [], ins. repeat split; [constructor|exact C].
  - inversion C as [|xs y rest ys Pick More Eq]; subst.
    destruct (prepared_split _ _ _ (eq_sym Eq)) as (pre & post & -> & A & B).
    rewrite <- B in More. destruct (IH _ More) as (gs & tail & -> & Body & Good & End).
    exists (Group pre [e] :: gs), tail. cbn [flat_map source chosen app].
    split; [now rewrite app_assoc|]. split; [now rewrite Body|]. split; [|exact End].
    constructor; [|exact Good]. unfold interval. cbn [source chosen]. rewrite A.
    rewrite <- (app_nil_r xs). constructor; [exact Pick|constructor].
Qed.

Definition residual b gs := skipn (List.length (flat_map source gs)) (b_insts b).

Definition ending xs j es ej :=
  match ej with
  | EJumpPlain p => p = j /\ prepared_insts xs = []
  | _ => exists hidden, covers selected_chunk (prepared_insts xs) hidden /\
      branch_form (rev (es ++ hidden)) j (rev es) ej
  end.

Definition aligned pl b eb gs :=
  b_label b = eb_label eb /\ b_phis b = eb_phis eb /\
  b_insts b = flat_map source gs ++ residual b gs /\ eb_insts eb = flat_map chosen gs /\
  ejump_targets (eb_jump eb) = jump_targets (b_jump b) /\
  ending (residual b gs) (lower_jump (pl_ret pl) (pl_return pl) (b_jump b))
    (eb_insts eb) (eb_jump eb) /\ Forall interval gs.

Definition aligned_function f pl := Forall2 (fun b eb => exists gs, aligned pl b eb gs)
  (fn_blocks f) (allocated_blocks pl).

(** The loop example uses this name for its two empty bodies. *)
Definition direct_function := aligned_function.

(** The allocator examines the end of a block in reverse order. In
    execution order the comparison follows the arithmetic that feeds it. *)
Lemma branch_suffix full j body ej : branch_form full j body ej ->
  ejump_targets ej = pjump_targets j /\ exists hidden, rev full = rev body ++ hidden /\
    forall xs, covers selected_chunk (prepared_insts xs) hidden -> ending xs j (rev body) ej.
Proof.
  intro Shape. destruct Shape; split; try reflexivity.
  - exists []. split; [now rewrite app_nil_r|]. intros xs C. split; [reflexivity|now inversion C].
  - cbn [rev]. eexists. split; [reflexivity|]. intros xs C. eexists. split; [exact C|].
    rewrite rev_app_distr, rev_involutive. constructor.
  - cbn [rev]. rewrite <- app_assoc. eexists. split; [reflexivity|].
    intros xs C. eexists. split; [exact C|]. rewrite rev_app_distr, rev_involutive.
    now apply compare_pair.
Qed.

Theorem lower_aligned sy f pl : lower_function sy f = Some pl -> aligned_function f pl.
Proof.
  intro Lower. destruct (lowered_blocks _ _ _ Lower) as (payload & reads & _ & Blocks).
  assert (Ret : pl_ret pl = fn_ret f).
  { unfold lower_function in Lower.
    destruct (fused_blocks _ _); [|discriminate]. destruct (signature _ _); [|discriminate].
    destruct (return_protocol _); [|discriminate].
    destruct (Abi.frame_of _ _ _ _); [|discriminate]. destruct (all_some _ _); [|discriminate].
    destruct (public_object _); [|discriminate]. injection Lower as <-. reflexivity. }
  unfold aligned_function. rewrite allocated_blocks_map.
  set (counts := plan_read_counts_acc _ _). clearbody counts.
  induction Blocks as [|b pb bs pbs Block More IH]; [constructor|].
  constructor; [|exact IH]. destruct Block as (Name & Phis & Jump & fis & F & L).
  destruct (fusion_chunks _ _ _ _ _ F) as (code & -> & Chunks).
  pose proof (abi_chunks _ _ _ _ _ _ Chunks L) as Plan.
  destruct (flight_chunks counts _ _ 0%Z [] Plan) as (es & Built & Body).
  pose proof (branch_choice counts pb) as Branch. rewrite Built, app_nil_r, Jump, <- Ret in Branch.
  destruct (branch_suffix _ _ _ _ Branch) as (Targets & hidden & Split & End).
  rewrite !rev_involutive in Split. rewrite rev_involutive in End. rewrite Split in Body.
  destruct (restore_groups _ _ _ Body) as (gs & tail & Src & Dst & Good & Last).
  assert (Tail : residual b gs = tail).
  { unfold residual. now rewrite Src, skipn_app, skipn_all, Nat.sub_diag. }
  destruct (selected_header counts pb) as [N P]. exists gs. unfold aligned. rewrite Tail.
  split; [now rewrite N|]. split; [now rewrite P|]. split; [exact Src|]. split; [exact Dst|].
  split; [rewrite Targets; exact (proj1 (lowered_jump _ _ _))|]. split; [exact (End _ Last)|exact Good].
Qed.

(** A successful module build supplies both the line listing and the
    source intervals for every function on the allocated path. *)
Theorem emitted_alignment md outputs index f :
  force_pieces (module_code_allocated md) = Some outputs ->
  nth_error md index = Some (IFunc f) -> setjmp_func f = false ->
  exists pl rc, lower_function (module_symbols md) f = Some pl /\
    allocated_context (module_symbols md) f pl = Some rc /\
    listing outputs index f pl rc /\ aligned_function f pl.
Proof.
  intros Built At Plain.
  destruct (emitted_listing _ _ _ _ Built At Plain) as (pl & rc & L & C & File).
  exists pl, rc. exact (conj L (conj C (conj File (lower_aligned _ _ _ L)))).
Qed.

Lemma block_groups f pl n b : aligned_function f pl -> nth_error (fn_blocks f) n = Some b ->
  exists eb gs, nth_error (allocated_blocks pl) n = Some eb /\ aligned pl b eb gs.
Proof.
  intro P. revert n. induction P as [|x y xs ys [gs Match] Rest IH]; intros [|n] At;
    try discriminate.
  - injection At as <-. exists y, gs. now split.
  - exact (IH n At).
Qed.

Section Positions.
Context (outputs : list (list (list line))) (index : nat) (f : func) (pl : plan) (rc : rctx).

Definition before_block n := head outputs index f pl rc ++ preceding_blocks rc n (allocated_blocks pl).
Definition target_name b := block_label (rc_cx rc) (b_label b).
Definition group_lines b gs := flat_map (reinst_lines rc (b_label b)) (flat_map chosen gs).
Definition jump_lines n b eb := rejump_lines rc (b_label b)
  (option_map eb_label (hd_error (skipn (S n) (allocated_blocks pl))))
  (eb_jump eb).

(** The label occupies its own line. A jump lands just past it, at
    the same address as the first instruction after the [[phi]] moves
    on the incoming edge. The final cut precedes any arithmetic or
    comparison that the terminator absorbed. *)
Inductive position : point -> nat -> list line -> Prop :=
| entering n b from : nth_error (fn_blocks f) n = Some b ->
    position (Enter (b_label b) from) (S (List.length (before_block n))) []
| executing n b eb pre rest : nth_error (fn_blocks f) n = Some b ->
    nth_error (allocated_blocks pl) n = Some eb -> aligned pl b eb (pre ++ rest) ->
    position (Exec (b_label b) (flat_map source rest ++ residual b (pre ++ rest)) (b_jump b))
      (List.length (before_block n ++ label (target_name b) :: group_lines b pre))
      (match rest with [] => jump_lines n b eb | g :: _ => group_lines b [g] end).

Definition located_at l pc := lf_fn (lc_frame l) = f /\
  exists lines, position (lf_at (lc_frame l)) pc lines.

Hypothesis Listing : listing outputs index f pl rc.
Hypothesis Alignment : aligned_function f pl.

Lemma block_lines_at n b eb gs : nth_error (allocated_blocks pl) n = Some eb ->
  aligned pl b eb gs -> exists tail, output_lines outputs = before_block n ++
    label (target_name b) :: group_lines b gs ++ jump_lines n b eb ++ tail.
Proof.
  intros At (Name & _ & _ & Body & _). destruct Listing as [tail File].
  exists (reblocks_lines_acc rc (skipn (S n) (allocated_blocks pl)) [] ++ tail).
  unfold before_block, target_name, group_lines, jump_lines.
  rewrite File, (body_split _ _ _ _ At), block_contents, <- Name, Body, <- !app_assoc.
  cbn [app]. now rewrite <- !app_assoc.
Qed.

Lemma group_append b xs ys : group_lines b (xs ++ ys) = group_lines b xs ++ group_lines b ys.
Proof. unfold group_lines. now rewrite !flat_map_app. Qed.

Theorem position_lines pt pc lines : position pt pc lines -> placed_at (output_lines outputs) pc lines.
Proof.
  intros [n b from At|n b eb pre rest At Here Match].
  - intros [|k] l Bad; discriminate.
  - destruct (block_lines_at _ _ _ _ Here Match) as [tail File].
    rewrite File, group_append, <- app_assoc.
    set (prefix := before_block n ++ label (target_name b) :: group_lines b pre).
    replace (before_block n ++ label (target_name b) :: group_lines b pre ++
      group_lines b rest ++ jump_lines n b eb ++ tail) with
      (prefix ++ group_lines b rest ++ jump_lines n b eb ++ tail)
      by (unfold prefix; rewrite <- app_assoc; reflexivity).
    destruct rest as [|g rest].
    + apply (placed_in_piece prefix (jump_lines n b eb) tail).
    + change (g :: rest) with ([g] ++ rest). rewrite group_append, <- app_assoc.
      apply placed_in_piece.
Qed.

Theorem resolve_block n b from pc : unique_labels (output_lines outputs) = true ->
  nth_error (fn_blocks f) n = Some b ->
  let dst := S (List.length (before_block n)) in
  label_pc (output_lines outputs) (target_name b) = Some dst /\
  next_pc (output_lines outputs) pc (Some (target_name b)) = Some dst /\
  position (Enter (b_label b) from) dst [].
Proof.
  intros Unique At dst. destruct (block_groups _ _ _ _ Alignment At) as (eb & gs & Here & Match).
  destruct (block_lines_at _ _ _ _ Here Match) as [tail File].
  assert (Lookup : label_pc (output_lines outputs) (target_name b) = Some dst).
  { exact (label_pc_at _ _ _ _ Unique File). }
  split; [exact Lookup|]. split; [exact Lookup|now constructor].
Qed.

Lemma first_group n b : nth_error (fn_blocks f) n = Some b ->
  exists lines, position (Exec (b_label b) (b_insts b) (b_jump b))
    (S (List.length (before_block n))) lines.
Proof.
  intro At. destruct (block_groups _ _ _ _ Alignment At) as (eb & gs & Here & Match).
  pose proof (executing n b eb [] gs At Here Match) as Start.
  rewrite length_app in Start. cbn [List.length group_lines flat_map] in Start.
  rewrite Nat.add_1_r in Start. rewrite (proj1 (proj2 (proj2 Match))). eexists. exact Start.
Qed.

Theorem prologue_end b bs : fn_blocks f = b :: bs ->
  let pre := head outputs index f pl rc in
  nth_error (output_lines outputs) (List.length pre) = Some (label (target_name b)) /\
  position (Enter (b_label b) None) (S (List.length pre)) [].
Proof.
  intros Blocks pre. assert (At : nth_error (fn_blocks f) 0 = Some b) by now rewrite Blocks.
  destruct (block_groups _ _ _ _ Alignment At) as (eb & gs & Here & Match).
  destruct (block_lines_at _ _ _ _ Here Match) as [tail File].
  assert (First : before_block 0 = pre) by (unfold before_block; cbn [preceding_blocks]; apply app_nil_r).
  rewrite <- First. split; [|now constructor]. rewrite File, nth_error_app2 by lia.
  now rewrite Nat.sub_diag.
Qed.
End Positions.
