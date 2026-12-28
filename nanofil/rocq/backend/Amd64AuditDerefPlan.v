(** We describe a pointer lookup followed by a second
    dereference. The plan names the lookup, the homes
    of the two words and the final load. We compute
    each intermediate position from those choices.

    The check compares the plan with the procedure.
    It inspects the actual register moves, the probe
    of the second header and the load after the full
    [[check]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Plan Layout EmitInst Amd64Word Amd64Machine
  Amd64Step Amd64Checks Amd64Access Amd64Guarded Amd64LoopGuard Amd64PointerReadAttemptState
  Amd64PointerReadAttemptEntry Amd64PointerReadAttempt Amd64ControlTargets
  Amd64ControlEntry Amd64AuditLines Amd64AuditGuard Amd64AuditDecode
  Amd64AuditEffect Amd64AuditDecodedRange Amd64AuditPointerSpill Amd64AuditLoadedGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Comparing decoded instructions

    Register spellings and displacements go through the
    normal decoder. We compare the resulting operations
    with the typed moves and loads in the plan. *)

Local Definition register_dec (x y : gpr) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Local Definition width_dec (x y : size) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Local Definition address_dec (x y : address) : {x = y} + {x <> y}.
Proof. decide equality; [apply Z.eq_dec|apply register_dec]. Defined.

Local Definition source_dec (x y : source) : {x = y} + {x <> y}.
Proof. decide equality; [apply Z.eq_dec|apply register_dec]. Defined.

Local Definition condition_dec (x y : condition) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Local Definition read_operation_dec (x y : read_operation) : {x = y} + {x <> y}.
Proof. decide equality. decide equality. apply Z.eq_dec. Defined.

Local Definition instruction_dec (x y : instr) : {x = y} + {x <> y}.
Proof.
  decide equality; first [apply register_dec|apply width_dec|apply address_dec|
                           apply source_dec|apply read_operation_dec|apply condition_dec|apply Z.eq_dec|decide equality].
Defined.

Local Definition comparison_dec (x y : comparison) : {x = y} + {x <> y}.
Proof. decide equality; first [apply register_dec | apply width_dec]. Defined.

Definition opcode_dec (x y : opcode) : {x = y} + {x <> y}.
Proof.
  decide equality; first [apply register_dec|apply width_dec|apply address_dec|
    apply comparison_dec|apply instruction_dec|apply string_dec|apply Z.eq_dec|apply bool_dec|
    decide equality; apply condition_dec].
Defined.

Local Definition decoded_dec (x y : option opcode) : {x = y} + {x <> y}.
Proof. decide equality. apply opcode_dec. Defined.

Definition matches_operations code pc ops :=
  let decoded := map audit_decode (firstn (List.length ops) (skipn pc code)) in
  if list_eq_dec decoded_dec decoded (map (@Some opcode) ops) then true else false.

Lemma matches_operations_spec code pc ops :
  matches_operations code pc ops = true <-> decoded_range code pc ops.
Proof.
  unfold matches_operations, decoded_range.
  destruct (list_eq_dec _ _ _); split; congruence.
Qed.

(** ## Computing the positions

    A direct transfer finishes the lookup and uses
    the two words immediately. A spill saves the
    address in a register and the lower word in a
    frame slot before restoring them for the check. *)

Record dereference_plan := DereferencePlan {
  lookup_pc : nat;
  lookup_block : name;
  lookup_index : string;
  spill_home : option (gpr * Z);
  load_width : size;
  load_destination : gpr;
  load_alignment : Z
}.

Definition pointer_pc p := lookup_pc p + read_offset AddressPart.

Definition pointer_moves p :=
  match spill_home p with
  | None => finish_pointer
  | Some (home,d) => spilled_pointer home d
  end.

Definition home_ok p :=
  match spill_home p with
  | None => true
  | Some (home,_) => negb (gpr_eqb home RCX || gpr_eqb home RBP)
  end.

Definition second_check_pc p := pointer_pc p + List.length (pointer_moves p).

Definition second_check p := GuardTest None (operand_size (load_width p)) Read (load_alignment p).

Definition second_header_pc p := second_check_pc p + 4.

Definition second_load_pc cx p := second_check_pc p + List.length (test_lines cx (second_check p)).

Definition second_load p :=
  Ordinary (ILoad (load_width p) (mkAddress RAX 0) (load_destination p)).

Definition second_reads cx p := [second_header_pc p;second_load_pc cx p].

(** ## Evidence from the code

    The branch target check rules out a jump into
    the middle of the lookup. The comparison of
    assembly lines verifies the exact branch targets
    and immediates of both conditional paths. *)

Definition check_plan code entry cx p :=
  checked_targets code entry &&
  instructions_at code (lookup_pc p) (read_region cx (lookup_block p) (lookup_index p)) &&
  home_ok p &&
  matches_operations code (pointer_pc p) (pointer_moves p) &&
  supported_test (second_check p) &&
  instructions_at code (second_check_pc p) (test_lines cx (second_check p)) &&
  matches_operations code (second_load_pc cx p) [second_load p].

Record matches_plan code entry cx p : Prop := {
  lookup_placed :
    placed_at code (lookup_pc p) (read_region cx (lookup_block p) (lookup_index p));
  lookup_entry : read_entry code entry (lookup_pc p) AddressPart;
  lookup_register : home_ok p = true;
  lookup_moves : decoded_range code (pointer_pc p) (pointer_moves p);
  second_supported : supported_check (operand_size (load_width p)) (load_alignment p);
  second_placed : placed_at code (second_check_pc p) (test_lines cx (second_check p));
  second_decoded : decoded_range code (second_load_pc cx p) [second_load p]
}.

Theorem check_plan_sound code entry cx p :
  check_plan code entry cx p = true -> matches_plan code entry cx p.
Proof.
  unfold check_plan. rewrite !andb_true_iff, !instructions_at_spec,
    !matches_operations_spec, supported_test_spec.
  intros ((((((Targets & Placed) & Home) & Moves) & Supported) & Guard) & Load).
  constructor; try assumption.
  intros _. exact (checked_read_entry _ _ _ _ _ _ Targets Placed).
Qed.

Lemma second_base code entry cx p :
  matches_plan code entry cx p ->
  placed_at code (second_check_pc p)
    (base_tests (failure_label_aligned cx (operand_size (load_width p)) Read (load_alignment p))).
Proof.
  intros Plan i l Line. apply (second_placed _ _ _ _ Plan).
  destruct i as [|[|[|[|i]]]]; [exact Line|exact Line|exact Line|exact Line|].
  destruct i; discriminate.
Qed.

Lemma second_header_decode code entry cx p l :
  matches_plan code entry cx p ->
  nth_error code (second_header_pc p) = Some l ->
  audit_decode l = Some (Ordinary (ILoad S64 (mkAddress RCX (-16)) RDX)).
Proof.
  intros Plan At.
  pose proof (second_placed _ _ _ _ Plan 4
    (ins "mov" "q" [mem (-16) "rcx";reg "rdx"]) eq_refl) as Read.
  unfold second_header_pc in At. rewrite Read in At. injection At as <-. reflexivity.
Qed.

Lemma second_load_decode code entry cx p l :
  matches_plan code entry cx p ->
  nth_error code (second_load_pc cx p) = Some l -> audit_decode l = Some (second_load p).
Proof.
  intros Plan At.
  destruct (decoded_range_at _ _ _ (second_decoded _ _ _ _ Plan) 0 _ eq_refl)
    as (op & Here & Typed).
  rewrite Nat.add_0_r, At in Here. now injection Here as ->.
Qed.
