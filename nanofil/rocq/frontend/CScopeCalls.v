(** A call can place its return value in registers or in a temporary
    buffer. Neither path replaces the destination saved for the function
    that contains the call. *)
From Stdlib Require Import List String Bool ZArith Arith.
From Nanofil Require Import Term Maps.
From Frontend Require Import CAst CPp CTypeAst CTypes CLowerState CLowerBuiltins CLower CLowerScope CScopeMemory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma normalized t v s : unchanged s (normalize_call_result t v s).
Proof. unfold normalize_call_result. follow. Qed.
Lemma aggregate t v a l s : keeps s (struct_call t v a l s).
Proof. unfold struct_call. follow. Qed.
#[local] Hint Resolve normalized aggregate : scope_steps.
Lemma call v t a c s : keeps s (call_result v t a c s).
Proof. unfold call_result. follow. Qed.
Lemma returned t a l s : keeps s (return_struct t a l s).
Proof. unfold return_struct. follow. Qed.
Lemma zero_return t s : keeps s (zero_ret t s).
Proof. unfold zero_ret. follow. Qed.

(** Looking up a global can record its address in the source map.
    The saved operands remain available through this update. *)
Lemma member a t n c s : keeps s (member_lv a t n c s).
Proof. unfold member_lv. follow. Qed.
Lemma decay p t c s : keeps s (decayed_place p t c s).
Proof. unfold decayed_place. follow. Qed.
Lemma ident n c s : keeps s (id_place n c s).
Proof.
  unfold id_place. destruct (lookup_ordinary _ _) as [[| |[]| |]|];
    unfold binding_obj, l_binding_context; cbv beta iota zeta; try solve [follow].
  match goal with |- context [l_let ?k ?op ?args s] =>
    pose proof (put k op args s) as H; destruct (l_let k op args s) as [v u] end.
  change (operands u = operands s) in H. follow.
Qed.
Lemma join t j a v b w s : keeps s (join_arms t j a v b w s).
Proof. unfold join_arms. follow. Qed.

(** Atomic aggregate loads copy the bits into a new temporary. The
    extra store and the optional fence leave both hidden names alone. *)
Lemma atomic t x a o s : keeps s (atomic_stored t x a o s).
Proof. unfold atomic_stored. follow. Qed.
Lemma atomic_load t p a c s : keeps s (atomic_su_loaded t p a c s).
Proof. unfold atomic_su_loaded. follow. Qed.
Lemma aligned x c s : keeps s (rmw_aligned x c s).
Proof. unfold rmw_aligned. follow. Qed.
