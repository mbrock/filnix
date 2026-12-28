(** A function name and a block name can both contain dots. Two
    different pairs can therefore give the same assembly label. We
    collect the names that each emitter defines and check them together
    before using a jump to locate a block in the file. *)

From Stdlib Require Import List String.
From Nanofil Require Import Term Syntax Semantics.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout Emit EmitData EmitThunk EmitModule Regs Located
  Amd64Flow Amd64ProcedureLoop Amd64LoopGuard Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64Labels Amd64AuditCompiler Amd64EmitSafety Amd64EmitListing
  Amd64EmitAllocation SelectLayout SelectEdges SelectTotal.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Names by source item

    A block defines its entry label even when the previous jump falls
    through. We also count local continuations and slow paths, including
    those in calls and global getters, by consulting each emitter. *)

Fixpoint block_names rc (bs : list eblock) :=
  match bs with
  | [] => []
  | b :: rest => block_label (rc_cx rc) (eb_label b) ::
      flat_map (fun i => symbolic_labels (reinst_lines rc (eb_label b) i)) (eb_insts b) ++
      symbolic_labels (rejump_lines rc (eb_label b) (option_map eb_label (hd_error rest))
        (eb_jump b)) ++ block_names rc rest
  end.

Lemma fragment_names {A} (emit : A -> list line) xs :
  symbolic_labels (flat_map emit xs) = flat_map (fun x => symbolic_labels (emit x)) xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. cbn [flat_map]. now rewrite symbolic_labels_app, IH.
Qed.

Lemma body_names rc bs : symbolic_labels (reblocks_lines_acc rc bs []) = block_names rc bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. rewrite emitted_cons, symbolic_labels_app, IH,
    block_contents. cbn [label symbolic_labels block_names].
  rewrite symbolic_labels_app, fragment_names. cbn [app]. now rewrite <- app_assoc.
Qed.

(** A failed item contributes no names to the test. We use the test
    together with [backend_ready], which excludes those failures. *)
Definition item_names sy it :=
  match it with
  | IFunc f =>
      match lower_function sy f with
      | None => []
      | Some pl => if setjmp_func f then symbolic_labels (function_code false pl) else
          match allocated_context sy f pl with
          | None => []
          | Some rc => symbolic_labels (allocated_head f pl rc) ++
              block_names rc (allocated_blocks pl) ++ symbolic_labels (allocated_tail f pl rc)
          end
      end
  | IData n lk a xs => symbolic_labels (data_lines n lk a xs)
  | IAlias n lk t => symbolic_labels (alias_lines sy n lk t)
  | IOutside _ _ => []
  end.

Lemma item_names_exact sy it ls : item_piece_allocated sy it tt = Some ls ->
  symbolic_labels (List.concat ls) = item_names sy it.
Proof.
  unfold item_piece_allocated, item_code_allocated, item_names.
  destruct it as [f| | |]; try discriminate;
    try solve [intro E; injection E as <-; cbn [wrap_single_lines List.concat]; now rewrite app_nil_r].
  destruct (lower_function sy f) as [pl|]; [|discriminate]. cbn beta iota zeta.
  rewrite allocation_listing. destruct (setjmp_func f).
  - intro E. injection E as <-. cbn [wrap_single_lines List.concat]. now rewrite app_nil_r.
  - destruct (allocated_context sy f pl) as [rc|]; [|discriminate]. intro E. injection E as <-.
    cbn [wrap_single_lines List.concat]. unfold allocated_listing.
    now rewrite app_nil_r, !symbolic_labels_app, body_names.
Qed.

Definition thunk_names sy md :=
  match lower_thunks sy md with
  | Some ts => flat_map (fun t => symbolic_labels (thunk_lines t)) ts
  | None => []
  end.

Lemma file_names sy md items outputs :
  force_pieces (map (item_piece_allocated sy) items ++ [thunks_piece_allocated sy md; end_piece]) = Some outputs ->
  symbolic_labels (output_lines outputs) = flat_map (item_names sy) items ++ thunk_names sy md.
Proof.
  unfold force_pieces, output_lines. revert outputs. induction items as [|it items IH]; intros outputs.
  - unfold thunks_piece_allocated, end_piece, thunk_names. cbn [map app all_some].
    destruct (lower_thunks sy md) as [ts|]; [|discriminate]. intro E. injection E as <-.
    cbn [List.concat flat_map app]. rewrite concat_app, symbolic_labels_app.
    rewrite <- flat_map_concat_map, fragment_names. now rewrite app_nil_r.
  - cbn [map app all_some]. destruct (item_piece_allocated sy it tt) as [ls|] eqn:Piece; [|discriminate].
    destruct (all_some _ _) as [rest|] eqn:Tail; [|discriminate]. intro E. injection E as <-.
    cbn [List.concat flat_map]. rewrite concat_app, symbolic_labels_app.
    now rewrite (item_names_exact _ _ _ Piece), (IH rest eq_refl), app_assoc.
Qed.

Definition module_names md :=
  let sy := module_symbols md in flat_map (item_names sy) md ++ thunk_names sy md.

(** The assembler model checks every symbolic label by spelling.
    [block_names] includes both branches of an unsigned conversion
    through the lines that [reinst_lines] emits. *)
Definition names_apart md := unique_labels (map label (module_names md)).

Theorem names_exact md outputs : force_pieces (module_code_allocated md) = Some outputs ->
  (names_apart md = true <-> unique_labels (output_lines outputs) = true).
Proof.
  intro Built. unfold names_apart. rewrite !unique_labels_spec, (file_names _ _ _ _ Built).
  fold (module_names md). assert (E : forall ns, symbolic_labels (map label ns) = ns).
  { induction ns; [reflexivity|]. cbn [map symbolic_labels label]. now rewrite IHns. }
  now rewrite E.
Qed.

Theorem ready_file md : Validate.valid md = Some true ->
  (backend_ready md = true /\ names_apart md = true <->
    exists outputs, force_pieces (module_code_allocated md) = Some outputs /\
      unique_labels (output_lines outputs) = true).
Proof.
  intro Valid. rewrite (backend_total_iff _ Valid). split.
  - intros [[outputs Built] Names]. exists outputs. split; [exact Built|now apply (names_exact _ _ Built)].
  - intros (outputs & Built & Names). split; [now exists outputs|now apply (names_exact _ _ Built)].
Qed.

(** ## Resolving jumps in a checked file

    The source index selects the function and the allocation fixes its
    frame. The name check then suffices for explicit jumps and for edges
    where the emitter lets execution fall through to the next label. *)

Section Resolution.
Context (md : module) (outputs : list (list (list line))) (index : nat)
  (f : func) (pl : plan) (rc : rctx).
Hypothesis Built : force_pieces (module_code_allocated md) = Some outputs.
Hypothesis Names : names_apart md = true.
Hypothesis At : nth_error md index = Some (IFunc f).
Hypothesis Allocated : setjmp_func f = false.
Hypothesis Lower : lower_function (module_symbols md) f = Some pl.
Hypothesis ContextOf : allocated_context (module_symbols md) f pl = Some rc.

Local Lemma file_listing : listing outputs index f pl rc.
Proof.
  destruct (emitted_listing _ _ _ _ Built At Allocated) as (p & c & L & C & File).
  rewrite Lower in L. injection L as <-. rewrite ContextOf in C. now injection C as <-.
Qed.

Corollary resolve_block_checked n b from pc : nth_error (fn_blocks f) n = Some b ->
  let dst := S (List.length (before_block outputs index f pl rc n)) in
  label_pc (output_lines outputs) (target_name rc b) = Some dst /\
  next_pc (output_lines outputs) pc (Some (target_name rc b)) = Some dst /\
  position outputs index f pl rc (Enter (b_label b) from) dst [].
Proof.
  exact (resolve_block _ _ _ _ _ file_listing (lower_aligned _ _ _ Lower) n b from pc
    (proj1 (names_exact _ _ Built) Names)).
Qed.

Corollary resolve_target_checked n b t pc : Validate.valid md = Some true ->
  nth_error (fn_blocks f) n = Some b -> In t (jump_targets (b_jump b)) ->
  let dest := block_label (rc_cx rc) (edge_label t) in
  exists dst, label_pc (output_lines outputs) dest = Some dst /\
    next_pc (output_lines outputs) pc (Some dest) = Some dst /\
    position outputs index f pl rc (Enter (edge_label t) (Some (b_label b))) dst [].
Proof.
  intro Valid. exact (resolve_target _ _ _ _ _ file_listing (lower_aligned _ _ _ Lower) md n b t pc
    (validated_function _ _ Valid (nth_error_In _ _ At)) (proj1 (names_exact _ _ Built) Names)).
Qed.

Corollary fallthrough_checked n b eb gs t : nth_error (allocated_blocks pl) n = Some eb ->
  aligned pl b eb gs -> to_next t (following pl n) = true ->
  let pc := jump_pc outputs index f pl rc n b gs + List.length (jump_lines pl rc n b eb) in
  let dest := block_label (rc_cx rc) (edge_label t) in
  nth_error (output_lines outputs) pc = Some (label dest) /\
  label_pc (output_lines outputs) dest = Some (S pc).
Proof.
  exact (fallthrough _ _ _ _ _ file_listing n b eb gs t (proj1 (names_exact _ _ Built) Names)).
Qed.
End Resolution.
