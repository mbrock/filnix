(** The emitter supplies rows for an allocated function. We show
    how a proof about one kind of block contributes to the safety
    of the whole function. The caller must still check the entry,
    the surrounding code and the edges between blocks.

    Each block proof can assume that its own code and rows
    occupy the same interval. We establish those positions as
    we traverse the emitter's list of blocks. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Text Amd64Machine Amd64Flow
  Amd64ProcedureLoop Amd64AuditDecode Amd64AuditClaims Amd64AuditTable
  Amd64AuditABIRun Amd64AuditInterface Amd64AuditSafety
  Amd64Survives Amd64StaticUsesLines Amd64EmitTable Amd64EmitLinear
  Amd64EmitStable Amd64EmitWords Amd64EmitBlock.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition ready a code cx table rc pc eb rest rows :=
  placed code pc (emitted_block rc eb rest) ->
  placed table pc rows ->
  certifies_at a code cx table pc (emitted_block rc eb rest) rows.

Lemma words_ready a code cx table rc pc k eb rest t rows :
  eb_jump eb = EJumpPlain (PJump (JGoto t)) ->
  redge_moves rc (eb_label eb) t "j" = [] ->
  Forall (supported_word rc k) (eb_insts eb) ->
  goto_block a code cx rc pc k eb rest t = Some rows ->
  checked_edge weaker table k
    (edge_pc code (S pc + List.length (block_instructions rc eb)) rc t (following rest)) = true ->
  ready a code cx table rc pc eb rest rows.
Proof.
  intros Jump Plain Supported Made Edge Here Slots.
  destruct (certify_goto_block a code cx rc pc k eb rest t Jump Plain Supported)
    as (xs & Produced & Block).
  rewrite Made in Produced. injection Produced as <-.
  exact (proj2 (Block table Here Slots Edge)).
Qed.

Lemma emitted_cons rc b bs :
  reblocks_lines_acc rc (b :: bs) [] =
    emitted_block rc b bs ++ reblocks_lines_acc rc bs [].
Proof.
  assert (Acc : forall blocks acc,
    reblocks_lines_acc rc blocks acc = rev acc ++ reblocks_lines_acc rc blocks []).
  { induction blocks as [|eb rest IH]; intro acc.
    - cbn [reblocks_lines_acc]. unfold rev'. now rewrite <- !rev_alt, app_nil_r.
    - cbn [reblocks_lines_acc]. rewrite (IH (rev_append _ acc)), (IH (rev_append _ [])).
      rewrite !rev_append_rev, !rev_app_distr, !rev_involutive. now rewrite app_assoc. }
  cbn [reblocks_lines_acc]. rewrite Acc, rev_append_rev, rev_app_distr, rev_involutive.
  reflexivity.
Qed.

(** ## Locating the rows

    The first block starts just after the prologue. Once we
    know that it supplies one row per line, we can apply the
    next proof at the line number that the emitter computed. *)

Fixpoint planned a code cx table rc produce pc (blocks : list eblock) : Prop :=
  match blocks with
  | [] => True
  | b :: rest =>
      ready a code cx table rc pc b rest (produce pc b rest) /\
      planned a code cx table rc produce (pc + List.length (emitted_block rc b rest)) rest
  end.

Lemma plan_checks a code cx table rc produce pc blocks :
  planned a code cx table rc produce pc blocks ->
  placed code pc (reblocks_lines_acc rc blocks []) ->
  placed table pc (body_rows rc produce pc blocks) ->
  local_checks rc code table weaker (abi_transfer a code cx) produce pc blocks.
Proof.
  revert pc. induction blocks as [|b rest IH]; intros pc Plan Lines Rows; [exact I|].
  destruct Plan as [Block More]. rewrite emitted_cons in Lines.
  apply placed_append in Lines as [Here Later].
  cbn [body_rows] in Rows. apply placed_append in Rows as [Slots Next].
  destruct (Block Here Slots) as [Width Checked]. rewrite Width in Next.
  exact (conj Width (conj Checked (IH _ More Later Next))).
Qed.

(** ## Safety at the typed entry

    This theorem uses the same caller and poll assumptions
    as the ordinary audit. We can combine proofs for supported
    blocks with direct checks of any remaining rows. *)

Theorem allocated_safe sy f pl code spec :
  function_interface sy f = Some spec ->
  function_code_allocated sy f pl = Some code ->
  exists rc tail,
    allocated_context sy f pl = Some rc /\
    code = allocated_head f pl rc ++ reblocks_lines_acc rc (allocated_blocks pl) [] ++ tail /\
    forall header footer produce,
    let base := List.length (allocated_head f pl rc) in
    let blocks := allocated_blocks pl in
    let body := body_rows rc produce base blocks in
    let table := header ++ body ++ footer in
    let step := abi_transfer (bounds spec) code (context spec) in
    List.length header = base ->
    List.length footer = List.length tail ->
    checked_edge weaker table starts (label_pc code (symbol spec)) = true ->
    check_rows code weaker step table 0 header = true ->
    planned (bounds spec) code (context spec) table rc produce base blocks ->
    check_rows code weaker step table (base + List.length body) footer = true ->
    safe_entry sy f spec code.
Proof.
  intros Spec Compiled.
  destruct (allocated_table sy f pl code (symbol spec) starts weaker
    (abi_transfer (bounds spec) code (context spec)) Compiled)
    as (rc & tail & Context & Layout & Combine).
  exists rc,tail. split; [exact Context|]. split; [exact Layout|].
  intros header footer produce base blocks body table step Head Tail Entry Prologue Plan Epilogue.
  apply (entry_permissions _ _ _ _ Spec).
  apply (abi_table_sound _ _ _ (context spec) table).
  apply (Combine header footer produce Head Tail Entry Prologue); [|exact Epilogue].
  apply (plan_checks _ _ _ _ _ _ _ _ Plan).
  - rewrite Layout. apply placed_slice.
  - change (placed table base body). rewrite <- Head. apply placed_slice.
Qed.

(** ## Certifying a class of inputs

    A producer must supply a plan, an allocation,
    the ordinary listing and a table that passes
    the control checker. The checker may recognize
    checks on the way into a label or use only the
    facts that the previous instruction recorded.
    Both variants establish the same calling
    convention and memory policy. *)

Definition table_checker :=
  Amd64AuditWorld.call_bounds -> list line -> string -> ctx -> list (option knowledge) -> bool.

Definition checker_sound (check : table_checker) :=
  forall a code entry cx table, check a code entry cx table = true -> procedure_abi a code entry.

Definition certifies_by (check : table_checker) (family : Syntax.module -> Prop)
    (produce : Syntax.module -> func -> plan -> rctx -> list line -> interface -> option (list (option knowledge))) :=
  forall md, valid md = Some true -> family md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  exists pl rc code it table,
    lower_function sy f = Some pl /\
    allocated_context sy f pl = Some rc /\
    function_code_allocated sy f pl = Some code /\
    item_code_allocated sy (IFunc f) = Some code /\
    function_interface sy f = Some it /\
    produce md f pl rc code it = Some table /\
    check (bounds it) code (symbol it) (context it) table = true.

Theorem certified_safe_by check family produce :
  checker_sound check -> certifies_by check family produce ->
  forall md, valid md = Some true -> family md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  exists code it, item_code_allocated sy (IFunc f) = Some code /\
    function_interface sy f = Some it /\ safe_entry sy f it code.
Proof.
  intros Sound Certified md Valid Shape f Member sy.
  destruct (Certified md Valid Shape f Member) as (pl & rc & code & it & table & _ & _ & _ & Item & Spec & _ & Pass).
  exists code,it. split; [exact Item|]. split; [exact Spec|].
  exact (entry_permissions _ _ _ _ Spec (Sound _ _ _ _ _ Pass)).
Qed.

(** An ordinary table compares the outgoing facts
    directly with the requirements at the target. *)
Definition certifies := certifies_by abi_table.

Theorem certified_safe family produce :
  certifies family produce ->
  forall md, valid md = Some true -> family md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  exists code it, item_code_allocated sy (IFunc f) = Some code /\
    function_interface sy f = Some it /\ safe_entry sy f it code.
Proof.
  exact (certified_safe_by _ family produce abi_table_sound).
Qed.
