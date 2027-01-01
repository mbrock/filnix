(** The register emitter builds moves in reverse. Its accumulators
    preserve the absence of weak declarations through both entry
    conventions and through the argument and result moves of a call. *)
From Stdlib Require Import List String ZArith.
From Backend Require Import Asm Plan Layout EmitInst Regs WeakLines.
Import ListNotations.
Local Open Scope list_scope.

Lemma load rc v k r : clean (rload rc v k r).
Proof. lines. Qed.
Lemma into rc v h x y : clean (rload_into rc v h x y).
Proof. lines. Qed.
Lemma lower rc v r : clean (rlower_load rc v r).
Proof. lines. Qed.
Lemma store rc s k : clean (rstore_key rc s k).
Proof. lines. Qed.
Lemma moves fuel ms acc : clean acc -> clean (compile_pmoves_fuel fuel ms acc).
Proof. revert ms acc. induction fuel; intros ms acc C; destruct ms; cbn [compile_pmoves_fuel]; lines. Qed.
Lemma shim ws ls acc : clean acc -> clean (private_shim_acc ws ls acc).
Proof. revert ls acc. induction ws; intros ls acc C; cbn [private_shim_acc]; lines. Qed.
Lemma incoming rc l w : clean (rincoming_word rc l w).
Proof. lines. Qed.
Ltac basics := first [simple apply load | simple apply into | simple apply lower | simple apply store
  | simple apply moves | simple apply shim | simple apply incoming].
Local Ltac lines := scan basics.
Lemma typed rc priv ws ls acc : clean acc -> clean (rtyped_incoming_acc rc priv ws ls acc).
Proof. revert ls acc. induction ws; intros ls acc C; cbn [rtyped_incoming_acc]; lines. Qed.
Lemma public rc ws ls acc : clean acc -> clean (rpublic_incoming_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros ls acc C; cbn [rpublic_incoming_acc]; lines. Qed.
Lemma roots fuel i base skip : clean (rlower_entry_stores fuel i base skip).
Proof. revert i. induction fuel; intro i; cbn [rlower_entry_stores]; lines. Qed.
Lemma zeroing n base skip : clean (rlowers_zeroing n base skip).
Proof.
  unfold rlowers_zeroing. pose proof (roots (Z.to_nat n) 0%Z base skip) as C.
  destruct (rlower_entry_stores _ _ _ _); lines.
Qed.
Lemma prologue rc p : clean (rentry_lines rc p).
Proof. scan ltac:(first [basics | simple apply typed | simple apply public | simple apply zeroing]). Qed.

Lemma word rc s r : clean (rword_reg_load rc s r).
Proof. lines. Qed.
Local Ltac arguments := scan ltac:(first [basics | simple apply word]).
Lemma stack rc ws ls acc : clean acc -> clean (rtyped_stack_args_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros ls acc C; cbn [rtyped_stack_args_acc]; arguments. Qed.
Lemma regs rc ws ls acc : clean acc -> clean (rtyped_register_args_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros ls acc C; cbn [rtyped_register_args_acc]; arguments. Qed.
Lemma pstack rc ws ls acc : clean acc -> clean (rprivate_stack_args_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros ls acc C; cbn [rprivate_stack_args_acc]; arguments. Qed.
Lemma pregs rc ws ls acc : clean acc -> clean (rprivate_reg_args_acc rc ws ls acc).
Proof. revert ls acc. induction ws; intros ls acc C; cbn [rprivate_reg_args_acc]; arguments. Qed.
Lemma slots rc ks rs acc : clean acc -> clean (rreg_slot_stores_acc rc ks rs acc).
Proof. revert rs acc. induction ks; intros rs acc C; cbn [rreg_slot_stores_acc]; lines. Qed.
Lemma copies rc ks off acc : clean acc -> clean (rbuffer_slot_copies_acc rc ks off acc).
Proof. revert off acc. induction ks; intros off acc C; cbn [rbuffer_slot_copies_acc]; lines. Qed.
Lemma gprs rc ts rs acc : clean acc -> clean (rtyped_result_gprs_acc rc ts rs acc).
Proof. revert rs acc. induction ts; intros rs acc C; cbn [rtyped_result_gprs_acc]; lines. Qed.
Lemma xmms rc ts rs acc : clean acc -> clean (rtyped_result_xmms_acc rc ts rs acc).
Proof. revert rs acc. induction ts; intros rs acc C; cbn [rtyped_result_xmms_acc]; lines. Qed.
Lemma results rc ws rs acc : clean acc -> clean (rtyped_return_loads_acc rc ws rs acc).
Proof. revert rs acc. induction ws; intros rs acc C; cbn [rtyped_return_loads_acc]; lines. Qed.
Lemma words rc ws off acc : clean acc -> clean (rbuffer_words_acc rc ws off acc).
Proof. revert off acc. induction ws; intros off acc C; cbn [rbuffer_words_acc]; lines. Qed.
Lemma zero fuel off : clean (zero_words fuel off).
Proof. revert off. induction fuel; intro off; cbn [zero_words]; lines. Qed.
Lemma save cx flag ks off : clean (setjmp_payload_copy cx flag ks off).
Proof. revert off. induction ks; intro off; cbn [setjmp_payload_copy]; lines. Qed.
Local Ltac calls := first [basics | simple apply word | simple apply stack | simple apply regs
  | simple apply pstack | simple apply pregs | simple apply slots | simple apply copies
  | simple apply gprs | simple apply xmms | simple apply zero | simple apply save].
Lemma action rc b idx a : clean (raction_lines rc b idx a).
Proof. scan calls. Qed.
