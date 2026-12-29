(** We look backwards from an arrival at a pointer store
    to recover the result of earlier instructions. The
    machine must have executed the instructions immediately
    before that arrival. A branch to a label cannot enter
    the middle of any of these sequences. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Checks Amd64Flow Amd64Aux Amd64Barrier Amd64Procedure
  Amd64ProcedureFlow Amd64LoopGuard Amd64LoopAttempt Amd64PointerReadAttemptState
  Amd64AuditLines Amd64AuditGuard Amd64AuditWorld Amd64AuditClaims
  Amd64AuditShadowWord Amd64AuditWriteLayout.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The masked array pointer

    The second header word combines a pointer and two
    bytes of flags. The three instructions that extract
    the pointer also set the zero flag. We recover both
    results before the conditional jump. *)

Lemma masked_register rt hs u v :
  run_flow rt hs aux_of_lower u = Some (None,v,[]) ->
  get_reg S64 RDX v = array_pointer v /\ flags v ZF = (array_pointer v =? 0).
Proof.
  set (x := set_reg S64 RDX (aux_word u) u).
  set (y := set_reg S64 RSI aux_pointer_mask x).
  set (a := get_reg S64 RDX y).
  set (b := get_reg S64 RSI y).
  set (t := set_flags (hs 2%nat) (binary_flags BAnd S64 a b)
              (set_reg S64 RDX (Z.land a b) y)).
  unfold run_flow, aux_of_lower. cbn [forward]. unfold flow_step.
  change (check_step (hs O) _ u) with
    (match step (hs O) (ILoad S64 (mkAddress RCX (-8)) RDX) u with
     | Next w => Some (@None string,w) | _ => None end).
  cbn [step]. destruct (accessible S64 _ u); [|discriminate].
  intro H. change (Some (None,t,[]) = (Some (None,v,[]) : flow_result)) in H.
  injection H as <-.
  assert (Masked : Z.land a b = array_pointer u).
  { unfold a, b, y, x. rewrite get_set_reg_other by discriminate.
    rewrite !get_set_reg_same by reflexivity.
    rewrite (wrap_small S64 (aux_word u)) by apply read_at_range.
    change (Z.land (aux_word u) aux_pointer_mask = (aux_word u) mod 2 ^ 48). apply aux_mask. }
  change (get_reg S64 RDX t = array_pointer u /\ (Z.land a b =? 0) = (array_pointer u =? 0)).
  split; [|now rewrite Masked]. unfold t.
  rewrite get_reg_set_flags, get_set_reg_same by reflexivity. rewrite Masked.
  apply wrap_small. unfold array_pointer. change (size_modulus S64) with (2^64).
  pose proof (Z.mod_pos_bound (aux_word u) (2^48) ltac:(lia)). lia.
Qed.

Lemma masked_before rt hs entry code s pc n v :
  instructions_before code pc aux_of_lower = true ->
  arrives rt hs entry code s n pc v ->
  get_reg S64 RDX v = array_pointer v /\ flags v ZF = (array_pointer v =? 0).
Proof.
  rewrite instructions_before_spec. intros (start & -> & Placed) Seen.
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Placed
    ltac:(repeat constructor) ltac:(repeat constructor) Seen)
    as (k & u & _ & _ & Run).
  exact (masked_register _ _ _ _ Run).
Qed.

Lemma array_before rt hs entry code s pc n v a w storage k root :
  well_placed a w -> store_layout a w storage -> holds_all a w k v ->
  write_root k = Some root -> instructions_before code pc aux_of_lower = true ->
  arrives rt hs entry code s n pc v ->
  get_reg S64 RDX v = Amd64AuditShadowLayout.array_base storage (root_word w root) /\
  flags v ZF = false.
Proof.
  intros Layout Metadata Known Root Prefix Seen.
  destruct (masked_before _ _ _ _ _ _ _ _ Prefix Seen) as [Value Flag].
  destruct (write_root_sound _ _ _ _ _ Layout Known Root) as [Lower Grant].
  destruct (write_region _ _ _ _ Layout Grant) as (obj & Found & _).
  pose proof (root_address _ _ _ Layout (proj1 Grant)) as Eq. rewrite <- Lower in Eq.
  rewrite (know_array _ _ _ _ _ _ Layout (store_metadata _ _ _ Metadata)
             (proj1 Known) Eq Found), Lower in Value, Flag.
  split; [exact Value|]. rewrite Flag. apply Z.eqb_neq.
  exact (proj1 (writable_array _ _ _ Metadata _ _ Grant)).
Qed.

(** ## The two short paths

    When the array already exists the branch skips
    allocation. A literal null lower word skips the
    marking barrier. The checks below identify the two
    impossible fallthroughs by their actual instructions. *)

Definition follows_nonzero code pc :=
  match preceding_target code pc with
  | Some target => instructions_before code pc [ins0 "jnz" [sym target]]
  | None => false
  end.

Lemma fell_through rt hs entry code s pc n v :
  follows_nonzero code pc = true ->
  arrives rt hs entry code s n pc v -> flags v ZF = true.
Proof.
  unfold follows_nonzero. destruct (preceding_target code pc) as [target|]; [|discriminate].
  rewrite instructions_before_spec. intros (start & -> & Placed) Seen.
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Placed
    ltac:(repeat constructor) ltac:(repeat constructor) Seen) as (k & u & _ & _ & Run).
  change (Some ((if negb (flags u ZF) then Some target else None),u,[]) =
          (Some (None,v,[]) : flow_result)) in Run.
  destruct (flags u ZF) eqn:Flag; [|discriminate].
  injection Run as <-. exact Flag.
Qed.

Definition zero_barrier target :=
  [ins "mov" "q" [imm 0;reg "rsi"]; ins "test" "q" [reg "rsi";reg "rsi"];
   ins0 "jz" [sym target]].

Definition follows_clear code pc :=
  match preceding_target code pc with
  | Some target => instructions_before code pc (zero_barrier target)
  | None => false
  end.

Lemma cleared_barrier rt hs entry code s pc n v :
  follows_clear code pc = true ->
  arrives rt hs entry code s n pc v -> False.
Proof.
  unfold follows_clear. destruct (preceding_target code pc) as [target|]; [|discriminate].
  rewrite instructions_before_spec. intros (start & -> & Placed) Seen.
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Placed
    ltac:(repeat constructor) ltac:(repeat constructor) Seen) as (k & u & _ & _ & Run).
  discriminate.
Qed.

(** ## Two input values

    The marking test reads a runtime symbol. The clearing
    sequence supplies zero in both source registers.
    We recover the register contents before asking whether
    the following memory instruction can succeed. *)

Definition marking_load := [ins "mov" "q" [gotpcrel marking_symbol;reg "rax"]].

Lemma marking_before rt hs entry code s pc n v p :
  symbol_address rt marking_symbol = Some p ->
  instructions_before code pc marking_load = true ->
  arrives rt hs entry code s n pc v -> get_reg S64 RAX v = wrap S64 p.
Proof.
  intros Symbol. rewrite instructions_before_spec. intros (start & -> & Placed) Seen.
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Placed
    ltac:(repeat constructor) ltac:(repeat constructor) Seen) as (k & u & _ & _ & Run).
  unfold marking_load, run_flow in Run. cbn [forward] in Run.
  change (flow_step rt _ _ u) with (symbolic_address rt marking_symbol "rax" u) in Run.
  unfold symbolic_address in Run. rewrite Symbol in Run.
  injection Run as <-. apply get_set_reg_same. reflexivity.
Qed.

Definition clear_inputs :=
  [ins "mov" "q" [imm 0;reg "rsi"];ins "mov" "l" [imm 0;reg "r9d"]].

Lemma cleared_inputs rt hs entry code s pc n v :
  instructions_before code pc clear_inputs = true ->
  arrives rt hs entry code s n pc v ->
  get_reg S64 RSI v = 0 /\ get_reg S64 R9 v = 0.
Proof.
  rewrite instructions_before_spec. intros (start & -> & Placed) Seen.
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Placed
    ltac:(repeat constructor) ltac:(repeat constructor) Seen) as (k & u & _ & _ & Run).
  injection Run as <-. split; reflexivity.
Qed.
