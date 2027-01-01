(** The object adapter may declare a weak getter, and a thunk may
    declare its own entry weak. Neither can weaken a direct target. *)
From Stdlib Require Import String List Bool ZArith.
From Backend Require Import Asm Plan Layout EmitObject EmitThunk WeakLines.
Import ListNotations.
Local Open Scope list_scope.

Lemma stack ts ls g : clean (adapter_stack ts ls g).
Proof. revert ls. induction ts; intro ls; cbn [adapter_stack]; lines. Qed.
Lemma registers ts ls g : clean (adapter_registers ts ls g).
Proof. revert ls. induction ts; intro ls; cbn [adapter_registers]; lines. Qed.
Lemma stores offs rs : clean (generic_reg_stores offs rs).
Proof. revert rs. induction offs; intro rs; cbn [generic_reg_stores]; lines. Qed.
Lemma copies dests off : clean (generic_buffer_copies dests off).
Proof. revert off. induction dests; intro off; cbn [generic_buffer_copies]; lines. Qed.
Lemma gprs rs offs : clean (generic_typed_gprs rs offs).
Proof. revert offs. induction rs; intro offs; cbn [generic_typed_gprs]; lines. Qed.
Lemma xmms rs offs : clean (generic_typed_xmms rs offs).
Proof. revert offs. induction rs; intro offs; cbn [generic_typed_xmms]; lines. Qed.
Ltac adapters := first [simple apply stack | simple apply registers | simple apply stores
  | simple apply copies | simple apply gprs | simple apply xmms].
Lemma objects cx p impl : clean (function_object_lines cx p impl).
Proof. scan adapters. Qed.

Lemma save ws ls ss : clean (save_mixed_words ws ls ss).
Proof. revert ls ss. induction ws; intros ls ss; cbn [save_mixed_words]; lines. Qed.
Lemma typed rs offs : clean (thunk_typed_loads rs offs).
Proof. revert offs. induction rs; intro offs; cbn [thunk_typed_loads]; lines. Qed.
Lemma loads offs rs : clean (thunk_reg_loads offs rs).
Proof. revert rs. induction offs; intro rs; cbn [thunk_reg_loads]; lines. Qed.
Lemma buffer srcs off : clean (thunk_buffer_copies srcs off).
Proof. revert off. induction srcs; intro off; cbn [thunk_buffer_copies]; lines. Qed.
Lemma thunk t : clean (thunk_lines t).
Proof. scan ltac:(first [adapters | simple apply save | simple apply typed | simple apply loads | simple apply buffer]). Qed.
