(** An indirect call reads a word from a function object. The listing
    tells us which label the linker must choose when several labels
    have that address. The compiler declares most entries as functions.
    For a private adapter, the object itself names the entry. *)

From Stdlib Require Import String List.
From Backend Require Import Asm Plan PlanTerm Layout EmitObject EmitThunk Regs
  Amd64File Amd64StaticUsesLines Amd64Survives Amd64AuditCompiler SelectLayout.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma function_entry code name :
  In (Dir (DType (LSym name) (LSym "function"))) code -> entry_label code name = true.
Proof. intro H. eapply entry_in; [exact H|now left]. Qed.

Lemma implementation_entry os i f pl rc :
  listing os i f pl rc ->
  entry_label (output_lines os) (impl_symbol (pl_sig (entry_plan f pl)) (cx_name (rc_cx rc))) = true.
Proof.
  intros [tail Code]. apply function_entry. rewrite Code. unfold head,allocated_head,symbol_lines.
  rewrite !in_app_iff. left. right. left. right. right. now left.
Qed.

Lemma getter_entry code getter fo :
  incl (object_getter getter fo) code -> entry_label code getter = true.
Proof. intro H. apply function_entry,H. now left. Qed.

Lemma variadic_entry code name body need ws res :
  incl (variadic_adapter name body need ws res) code -> entry_label code name = true.
Proof.
  intro H. apply function_entry,H. unfold variadic_adapter. cbn zeta.
  destruct (typed_locations _ _) as [[ls ns] nx]. right. now left.
Qed.

Lemma adapter_entry code fo fast name sig :
  incl (function_object_data fo fast name sig) code -> entry_label code name = true.
Proof.
  intro H. apply entry_in with (l := quad_sym name); [apply H; do 5 right|]; now left.
Qed.

Lemma thunk_entry code t srcs zeros :
  channel_offsets (ar_copies (th_result t)) = Some srcs ->
  channel_offsets (ar_zeros (th_result t)) = Some zeros ->
  incl (thunk_lines t) code -> entry_label code (entry_symbol (th_sig t) (name_text (th_name t))) = true.
Proof.
  intros Copies Zeros H. apply function_entry,H. unfold thunk_lines. cbn zeta.
  destruct (typed_locations _ _) as [[ls ns] nx]. rewrite Copies,Zeros.
  apply in_or_app. right. apply in_or_app. right. now left.
Qed.
