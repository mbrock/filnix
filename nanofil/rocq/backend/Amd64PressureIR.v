(** We run the IR function that keeps seven integers
    live across the store and load. The extra additions
    leave the pointer and the result alone. We prove that
    it has exactly the same outcomes and final memory as
    the smaller function, including on a failed check. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate Runtime Ops Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled
  Amd64Word Amd64Machine Amd64AuditWorld Amd64AuditAccess Amd64ByteFamily
  Amd64ByteSource Amd64ByteIR Amd64ByteIRSteps Amd64ByteIRCaller Amd64ByteIRSource
  Amd64ByteIRResult Amd64LocationPressure Amd64LocationSpills Amd64PressureFamily.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Evaluating an instruction sequence

    A bound lets us compute through several additions
    at once. If execution stops for a choice of fresh
    memory, the evaluator gives no answer. Any result
    that it does find determines every terminating run. *)

Fixpoint evaluate_steps ge fuel c : option (Memory.mem * Semantics.outcome) :=
  match fuel with
  | O => None
  | S k =>
      match step ge c with
      | Next u => evaluate_steps ge k u
      | Done o => Some (c_mem c,o)
      | _ => None
      end
  end.

Theorem evaluate_steps_iff ge fuel c m o :
  evaluate_steps ge fuel c = Some (m,o) ->
  forall m' o', returns_from ge c m' o' <-> m' = m /\ o' = o.
Proof.
  revert c. induction fuel as [|fuel IH]; intros c Run; [discriminate|].
  cbn [evaluate_steps] in Run.
  destruct (step ge c) eqn:Step; try discriminate.
  - intros m' o'. rewrite (returns_after _ _ _ _ _ Step). now apply IH.
  - injection Run as <- <-. intros m' o'. exact (returns_now _ _ _ _ _ Step).
Qed.

(** ## Running the larger function

    The first seven additions precede the check. The
    second block reads a byte and uses the integers
    after the load. The interpreter takes one step to
    enter each block and one to run each terminator.
    Together with the nineteen instructions this gives
    a budget of twenty-three steps on success. *)

Definition spilled_env n d := mkGenv (spilled_ir n d) [] InterpRuntime.free.

Definition spilled_start n d m p :=
  let fr := Semantics.mkFrame (spilled_function n d) (arguments_of_byte p) [] None
    (Enter (TAtom "entry") None) in
  mkConfig fr [] m 2.

Definition earlier_values p :=
  [(TAtom "g", WInt 21); (TAtom "f", WInt 13); (TAtom "e", WInt 8);
   (TAtom "d", WInt 5); (TAtom "c", WInt 3); (TAtom "b", WInt 2);
   (TAtom "a", WInt 1); (TAtom "p", WPtr p)].

Definition spilled_check n d m p :=
  mkConfig (Semantics.mkFrame (spilled_function n d) (earlier_values p) [] None
    (Exec (TAtom "entry")
      [ir{ %"chk0" : A = (Check 0 8 Write 1) %"p" };
       ir{ store Wl [%"chk0" + 0] <- #n }] ir{ goto "next" })) [] m 1.

Definition spilled_grant n d m p :=
  let e := put (TAtom "chk0") (WPtr p) (earlier_values p) in
  mkConfig (Semantics.mkFrame (spilled_function n d) e [] None
    (Exec (TAtom "entry") [ir{ store Wl [%"chk0" + 0] <- #n }] ir{ goto "next" })) [] m 1.

Lemma spilled_before n d m p :
  evaluate_steps (spilled_env n d) 23 (spilled_start n d m p) =
  evaluate_steps (spilled_env n d) 15 (spilled_check n d m p).
Proof. reflexivity. Qed.

Lemma spilled_decision n d m p :
  step (spilled_env n d) (spilled_check n d m p) =
  match access_res m (raw_address (ptr_addr p) 0) (ptr_cap p) 8 Write 1 with
  | Some (RVal _) => Next (spilled_grant n d m p)
  | Some (RTrap why) => Done (Trap why)
  | Some (RUnchecked why) => Done (Unchecked why)
  | None => Stuck "instruction"
  end.
Proof.
  cbn -[access_res raw_address spilled_function spilled_env].
  destruct (access_res _ _ _ _ _ _) as [[[]|why|why]|]; reflexivity.
Qed.

Lemma evaluate_successor ge fuel c u :
  step ge c = Next u ->
  evaluate_steps ge (S fuel) c = evaluate_steps ge fuel u.
Proof. intro Step. cbn [evaluate_steps]. now rewrite Step. Qed.

Definition spilled_after n d m p :=
  let e := put (TAtom "chk0") (WPtr p) (earlier_values p) in
  mkConfig (Semantics.mkFrame (spilled_function n d) e [] None
    (Exec (TAtom "entry") [] ir{ goto "next" })) [] (byte_written n m p) 1.

Definition with_sum p d :=
  let q := mkPtr (wrap S64 (wrap S64 (ptr_addr p) + wrap S64 d)) (ptr_cap p) in
  put (TAtom "h") (WPtr q) (put (TAtom "chk0") (WPtr p) (earlier_values p)).

Definition spilled_read n d m p :=
  mkConfig (Semantics.mkFrame (spilled_function n d) (with_sum p d) [] None
    (Exec (TAtom "next") (ir{ %"y" : W = (RawLoad (LdNarrow Ub) d) %"chk0" }
      :: seven_uses) ir{ ret %"y" })) [] (byte_written n m p) 0.

Definition spilled_uses n d m p :=
  let e := put (TAtom "y") (WInt (byte_value n d)) (with_sum p d) in
  mkConfig (Semantics.mkFrame (spilled_function n d) e [] None
    (Exec (TAtom "next") seven_uses ir{ ret %"y" })) [] (byte_written n m p) 0.

Lemma spilled_write n d m p :
  raw_address (ptr_addr p) 0 = ptr_addr p ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some ok ->
  step (spilled_env n d) (spilled_grant n d m p) = Next (spilled_after n d m p).
Proof.
  intros Zero Grant.
  cbn -[access_res raw_address store_bytes spilled_function spilled_env Z.modulo].
  now rewrite Zero, Grant.
Qed.

Lemma spilled_load n d m p :
  0 <= d < 8 -> objects_fit (m_regions m) ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some ok ->
  step (spilled_env n d) (spilled_read n d m p) = Next (spilled_uses n d m p).
Proof.
  intros Range Fit Grant.
  cbn -[int_load_res spilled_function spilled_env byte_written raw_address byte_value].
  now rewrite (byte_integer_load n d m p Range Fit Grant).
Qed.

(** ## The observable result

    The pending arithmetic takes eight steps. Its only
    effect on the result is the final conversion to a
    32-bit word, which leaves every byte unchanged. *)

Lemma spilled_eval n d m p :
  0 <= d < 8 -> objects_fit (m_regions m) ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some ok ->
  evaluate_steps (spilled_env n d) 23 (spilled_start n d m p) =
    Some (byte_written n m p,Ret (WInt (byte_value n d))).
Proof.
  intros Range Fit Grant. pose proof (byte_grant_bounds _ _ Fit Grant) as Limits.
  assert (Zero : raw_address (ptr_addr p) 0 = ptr_addr p).
  { unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. lia. }
  rewrite spilled_before.
  assert (Check : step (spilled_env n d) (spilled_check n d m p) = Next (spilled_grant n d m p)).
  { now rewrite spilled_decision, Zero, Grant. }
  rewrite (evaluate_successor _ _ _ _ Check).
  rewrite (evaluate_successor _ _ _ _ (spilled_write n d m p Zero Grant)).
  change (evaluate_steps (spilled_env n d) 10 (spilled_read n d m p) =
          Some (byte_written n m p,Ret (WInt (byte_value n d)))).
  rewrite (evaluate_successor _ _ _ _ (spilled_load n d m p Range Fit Grant)).
  change (Some (byte_written n m p,Ret (WInt (byte_value n d mod 2 ^ 32))) =
          Some (byte_written n m p,Ret (WInt (byte_value n d)))).
  rewrite Z.mod_small; [reflexivity|]. pose proof (byte_value_range n d). lia.
Qed.

Lemma spilled_denied n d m p why :
  0 <= ptr_addr p < 2 ^ 64 ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some (RTrap why) ->
  evaluate_steps (spilled_env n d) 23 (spilled_start n d m p) =
    Some (m,Trap why).
Proof.
  intros Range Denied. rewrite spilled_before.
  assert (Zero : raw_address (ptr_addr p) 0 = ptr_addr p).
  { unfold raw_address. rewrite Z.add_0_r. now apply Z.mod_small. }
  cbn [evaluate_steps]. rewrite spilled_decision, Zero, Denied. reflexivity.
Qed.

(** ## Agreement on input programs

    We look up the same exported name in the two
    validated modules. The comparison uses the memory
    and pointer passed by the caller, including a null
    or read-only capability. *)

Lemma spilled_source_run n d m p m' o :
  0 <= d < 8 ->
  (byte_source_run (spilled_source n d) m p m' o <->
    returns_from (spilled_env n d) (spilled_start n d m p) m' o).
Proof.
  intro Range.
  assert (Lookup : find_fn (spilled_env n d) (TAtom "read_byte") =
    Some (Semantics.Defined (spilled_function n d))) by reflexivity.
  assert (Frame : call_frame (spilled_function n d) [WPtr p] =
    Some (c_frame (spilled_start n d m p))) by reflexivity.
  split.
  - intros (md & f & fr & t & Build & Valid & Found & Start & Path).
    rewrite (spilled_final _ _ Range) in Build. injection Build as <-.
    change (find_fn (spilled_env n d) (TAtom "read_byte") = Some (Semantics.Defined f)) in Found.
    rewrite Lookup in Found. injection Found as <-. rewrite Frame in Start.
    injection Start as <-. now exists t.
  - intros (t & Run).
    exists (spilled_ir n d), (spilled_function n d), (c_frame (spilled_start n d m p)), t.
    split; [exact (spilled_final n d Range)|]. split; [exact (spilled_valid n d Range)|].
    exact (conj Lookup (conj Frame Run)).
Qed.

Theorem spilled_equivalent n d w m' o :
  0 <= d < 8 -> well_placed byte_bounds w ->
  (byte_source_run (spilled_source n d) (objects w) (byte_argument w) m' o <->
    byte_source_run (byte_source n d) (objects w) (byte_argument w) m' o).
Proof.
  intros Range Layout.
  rewrite (spilled_source_run _ _ _ _ _ _ Range), (byte_source_run_iff _ _ _ _ _ _ Range),
    (caller_result_iff _ _ _ _ _ Range Layout).
  unfold caller_result. destruct (caller_decision _ Layout) as [Grant|[why Denied]].
  - rewrite Grant. exact (evaluate_steps_iff _ _ _ _ _
      (spilled_eval n d _ (byte_argument w) Range (addresses_fit _ _ Layout) Grant) m' o).
  - rewrite Denied. exact (evaluate_steps_iff _ _ _ _ _
      (spilled_denied n d _ (byte_argument w) why (get_reg_range S64 RDX (initial w)) Denied) m' o).
Qed.
