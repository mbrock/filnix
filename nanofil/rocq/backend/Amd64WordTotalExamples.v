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

    One branch repeats a check made at entry.
    The emitter can recover the pointer in the same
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

Example repeated_across_blocks : declined repeated.
Proof. vm_compute. repeat split. Qed.

Definition local_uses :=
  ir_fn{ "export" "local"(P %"p", L %"c") -> RVoid {
    @"entry": => br %"c" ? "left" : "right";
    @"left":
      %"q" : A = (Check 0 16 Read 1) %"p";
      (Touch (TAtom "q"));
      %"x" : L = (RawLoad LdL 8) %"q"
      => goto "join";
    @"right":
      %"q" : A = (Check 0 16 Read 1) %"p";
      (Touch (TAtom "q"));
      %"x" : L = (RawLoad LdL 8) %"q"
      => goto "join";
    @"join": => ret void
  } }.

Example repeated_inside_blocks :
  valid [IFunc local_uses] = Some true /\ encodable_word local_uses = true /\
  option_map accepts (explain [IFunc local_uses] (module_symbols [IFunc local_uses]) local_uses) = Some true.
Proof. vm_compute. repeat split. Qed.
