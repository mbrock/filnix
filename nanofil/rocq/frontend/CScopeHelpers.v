(** Reading a bit field can convert the loaded value, and an atomic
    update can emit a loop. These operations change the current block
    without changing the caller's result buffer or the argument cursor. *)
From Stdlib Require Import List String Bool ZArith Arith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerBuiltins CLower CLowerScope
  CScopeMemory CScopeArithmetic.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma convert v t s : keeps s (convert_val v t s).
Proof. exact (convert_f_keeps op_fuel v t s). Qed.
Lemma complex t x y s : keeps s (cx_made t x y s).
Proof. exact (cx_made_f_keeps op_fuel t x y s). Qed.
Lemma unary o v c s : keeps s (unary_op o v c s).
Proof. exact (unary_f_keeps op_fuel o v c s). Qed.
Lemma binary o x y c s : keeps s (binary_op o x y c s).
Proof. exact (binary_f_keeps op_fuel o x y c s). Qed.
Lemma pointer v t i c s : keeps s (ptr_offset BAdd v t i convert_val c s).
Proof. apply addition. exact convert. Qed.
#[local] Hint Resolve convert unary binary : scope_steps.

Lemma converted v t s : keeps s (converted_val v t s).
Proof. unfold converted_val. follow. Qed.
Lemma assign e v t l s : keeps s (assign_convert e v t l s).
Proof. unfold assign_convert. destruct (assigned _ _ _ _); [apply converted|apply error]. Qed.
Lemma slot t a c s : keeps s (vla_slot t a c s).
Proof. unfold vla_slot. follow. Qed.
Lemma shifted k o v n s : unchanged s (l_shifted k o v n s).
Proof. unfold l_shifted. follow. Qed.
#[local] Hint Resolve shifted converted : scope_steps.
Lemma extended t w v s : keeps s (bits_extended t w v s).
Proof. unfold bits_extended. follow. Qed.
#[local] Hint Resolve extended : scope_steps.
Lemma read_place p c s : keeps s (place_read p c s).
Proof. unfold place_read. follow. Qed.
#[local] Hint Resolve read_place : scope_steps.
Lemma loaded p t c s : keeps s (place_loaded p t c s).
Proof. unfold place_loaded. follow. Qed.
Lemma write_place p v c s : keeps s (place_write p v c s).
Proof. unfold place_write. follow. Qed.

(** An atomic update computes its replacement before it knows which
    block supplies the loop's back edge. Patching that edge changes
    only the blocks and the current list of phi nodes. *)
Lemma replacement o old v t c s : keeps s (rmw_new o old v t c s).
Proof. unfold rmw_new. follow. Qed.
Lemma bits b v s : unchanged s (to_bits_v b v s).
Proof. unfold to_bits_v. follow. Qed.
Lemma from_bits b v s : unchanged s (from_bits_v b v s).
Proof. unfold from_bits_v. follow. Qed.
Lemma compare_bits k a b s : unchanged s (cas_equal k a b s).
Proof. unfold cas_equal. follow. Qed.
Lemma here s : unchanged s (l_here s).
Proof. unfold l_here. destruct (fs_cur _) as [[l ps]|]; apply same_scope,live. Qed.
Lemma label s : unchanged s (l_label s).
Proof. reflexivity. Qed.
#[local] Hint Resolve replacement bits from_bits compare_bits here label : scope_steps.
Lemma modify t a o v c s : keeps s (rmw t a o v c s).
Proof.
  unfold rmw. repeat lazymatch goal with
  | |- keeps _ (match ?r with _ => _ end) => step_case r; cbv beta iota zeta
  end.
  all: lazymatch goal with
  | |- keeps _ (LOk _ (l_start _ (l_term _ (patch_rmw_phi _ _ _ _ ?u)))) =>
    apply ok; unfold operands; rewrite start,finish; change (operands u = operands s); assumption
  | _ => follow end.
Qed.
