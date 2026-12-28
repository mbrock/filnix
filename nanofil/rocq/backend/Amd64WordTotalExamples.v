(** We run the source test on both sides of the
    boundary of the lowering theorem. The first
    example obtains a safe executable listing for
    a loop with a branch and a join. It computes
    only facts about the source function. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Validate IRNotation.
From Backend Require Import Abi Regs Amd64AuditInterface Amd64AuditSafety
  Amd64WordRecognize Amd64WordProduce Amd64WordExamples
  Amd64WordTotal Amd64WordDecide.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Example fork_compiles_safely :
  exists e, explain example_module example_symbols fork = Some e /\
    item_code_allocated example_symbols (IFunc fork) = Some (listing e) /\
    function_interface example_symbols fork = Some (convention e) /\
    accepts e = true /\ safe_entry example_symbols fork (convention e) (listing e).
Proof.
  apply validated_words_safe.
  - exact fork_valid.
  - now left.
  - apply encodable_word_spec. vm_compute. reflexivity.
Qed.

(** ## Validation and encoding

    The [[validator]] rejects a stale permission after
    a poll, even though its instructions have valid
    encodings. Conversely, the validator accepts a
    check that requires alignment beyond the emitter's
    limit. *)

Example stale_use_fits :
  encodable_word stale = true /\ valid [IFunc stale] = Some false.
Proof. vm_compute. split; reflexivity. Qed.

Example large_alignment :
  valid [IFunc aligned] = Some true /\ encodable_word aligned = false.
Proof. vm_compute. split; reflexivity. Qed.

Definition displaced :=
  ir_fn{ "export" "displaced"(P %"p") -> RVoid {
    @"entry":
      %"q" : A = (Check 0 16 Read 1) %"p";
      %"x" : L = (RawLoad LdL 8) %"q"
      => ret void
  } }.

Definition declined f :=
  valid [IFunc f] = Some true /\ native_word f = true /\ encodable_word f = false /\
  item_code_allocated (module_symbols [IFunc f]) (IFunc f) = None.

Example displaced_first : declined displaced.
Proof. vm_compute. repeat split. Qed.

(** ## A proof with two definitions

    Validation rejects repeated names in both examples.
    When called directly, the emitter can recover the pointer in the same
    block. It requires a unique definition to look
    up the proof across an edge. *)

Definition repeated :=
  ir_fn{ "export" "repeated"(P %"p", L %"c") -> RVoid {
    @"entry":
      %"q" : A = (Check 0 16 Read 1) %"p";
      (Touch (TAtom "q"))
      => br %"c" ? "left" : "right";
    @"left":
      %"q" : A = (Check 0 16 Read 1) %"p";
      (Touch (TAtom "q"))
      => goto "join";
    @"right": => goto "join";
    @"join":
      %"x" : L = (RawLoad LdL 8) %"q"
      => ret void
  } }.

Example repeated_across_blocks :
  valid [IFunc repeated] = Some false /\ native_word repeated = true /\
  encodable_word repeated = false /\
  item_code_allocated (module_symbols [IFunc repeated]) (IFunc repeated) = None.
Proof. vm_compute. repeat split. Qed.

Definition branch_loads proof_name result_name :=
  ir_fn{ "export" "local"(P %"p", L %"c") -> RVoid {
    @"entry": => br %"c" ? "left" : "right";
    @"left":
      %"q" : A = (Check 0 16 Read 1) %"p";
      (Touch (TAtom "q"));
      %"x" : L = (RawLoad LdL 8) %"q"
      => goto "join";
    @"right":
      %proof_name : A = (Check 0 16 Read 1) %"p";
      (Touch (TAtom proof_name));
      %result_name : L = (RawLoad LdL 8) %proof_name
      => goto "join";
    @"join": => ret void
  } }.

(** The whole-file examples use distinct names on the two branches. *)
Definition local_uses := branch_loads "r" "y".

Example repeated_inside_blocks :
  let f := branch_loads "q" "x" in
  valid [IFunc f] = Some false /\ encodable_word f = true /\
  option_map accepts (explain [IFunc f] (module_symbols [IFunc f]) f) = Some true.
Proof. vm_compute. repeat split. Qed.
