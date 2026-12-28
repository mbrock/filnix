(** A compiler can recognize several kinds of instruction
    sequence. We combine certificate producers in order.
    If the first one does not recognize the plan, the next
    one can try. The choice reads the plan and never runs
    the safety checker.

    For a single function we also connect the checked IR and
    its certificate to the public compiler on unchecked IR.
    The conclusion includes every piece of assembly that
    the compiler must produce. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout EmitModule Regs Amd64Compiled
  Amd64AuditInterface Amd64AuditSafety Amd64EmitSafety Amd64EmitValidate
  Amd64BufferModule PizlonateEvidenceProof Checks Compile.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition prefer (first next : producer) : producer :=
  fun md f pl rc code it =>
    match first md f pl rc code it with
    | Some rows => Some rows
    | None => next md f pl rc code it
    end.

Definition declines (family : Syntax.module -> Prop) (produce : producer) :=
  forall md, valid md = Some true -> family md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  forall pl, lower_function sy f = Some pl ->
  forall rc code it, produce md f pl rc code it = None.

Theorem certified_choice earlier later first next :
  certifies earlier first -> certifies later next ->
  declines later first ->
  certifies (fun md => earlier md \/ later md) (prefer first next).
Proof.
  intros First Next Fall md Valid [A|B] f Member sy.
  - destruct (First md Valid A f Member)
      as (pl & rc & code & it & table & Plan & Context & Emit & Item & Spec & Made & Pass).
    exists pl,rc,code,it,table. unfold prefer. rewrite Made. now repeat split.
  - destruct (Next md Valid B f Member)
      as (pl & rc & code & it & table & Plan & Context & Emit & Item & Spec & Made & Pass).
    exists pl,rc,code,it,table. unfold prefer.
    rewrite (Fall md Valid B f Member pl Plan). now repeat split.
Qed.

(** ## What successful compilation delivers

    We require the compiler to produce a complete listing
    and a table that the checker accepts for that listing.
    The safety claims cover the final IR and the typed
    native entry in the same statement. *)

Definition certified_compilation (produce : producer) mode src :=
  valid_unchecked_module src /\
  exists f it code,
    let md := [IFunc f] in
    final_module mode src = Some md /\
    valid md = Some true /\
    compile_allocated_checks mode src = Pieces (module_code_allocated md) /\
    safe_runs md (single_output code) /\
    certified_output produce md f it code.

Lemma compile_certified family produce mode src f :
  let md := [IFunc f] in
  certifies family produce -> family md ->
  valid_unchecked_module src ->
  final_module mode src = Some md ->
  valid md = Some true ->
  compile_allocated_checks mode src = Pieces (module_code_allocated md) ->
  module_thunk_calls (module_symbols md) md = [] ->
  certified_compilation produce mode src.
Proof.
  intros md All Shape Input Final Valid Compile Empty.
  destruct (All md Valid Shape f (or_introl eq_refl))
    as (pl & rc & code & it & table & _ & _ & _ & Item & Spec & _).
  pose proof (certified_single _ _ _ it code All Valid Shape Item Spec Empty) as Out.
  split; [exact Input|]. exists f,it,code.
  split; [exact Final|]. split; [exact Valid|]. split; [exact Compile|].
  split; [exact (validated_guards _ _ Valid (proj1 Out))|exact Out].
Qed.

Theorem compiled_entry produce mode src :
  certified_compilation produce mode src ->
  exists ps f it code,
    final_module mode src = Some [IFunc f] /\
    compile_allocated_checks mode src = Pieces ps /\
    force_pieces ps = Some (single_output code) /\
    function_interface (module_symbols [IFunc f]) f = Some it /\
    safe_entry (module_symbols [IFunc f]) f it code.
Proof.
  intros (_ & f & it & code & Final & _ & Comp & _ & Pieces & Spec & Safe & _).
  exists (module_code_allocated [IFunc f]),f,it,code.
  exact (conj Final (conj Comp (conj Pieces (conj Spec Safe)))).
Qed.
