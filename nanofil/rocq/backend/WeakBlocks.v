(** Instructions can introduce labels inside a block, but the emitter
    assigns no weak binding to a direct target there. This also holds
    for the extra moves on a branch and for the shared failure paths. *)
From Stdlib Require Import String List ZArith.
From Backend Require Import Asm Plan Layout EmitInst Emit Regs WeakLines WeakMoves.
Import ListNotations.
Local Open Scope list_scope.

Local Ltac lines := scan basics.
Lemma integer rc o k args dst x y : clean (rint_op_into rc o k args dst x y).
Proof. lines. Qed.
Lemma fp site rc o k args : clean (rfloat_op site rc o k args).
Proof. lines. Qed.
Lemma extended site rc o k args d : clean (rx87_inst site rc o k args d).
Proof. lines. Qed.
Lemma access rc b idx a : clean (rraw_access rc b idx a).
Proof. lines. Qed.
Lemma address rc o args dst x : clean (rflight_addr_into rc o args dst x).
Proof. lines. Qed.
Ltac operations := first [basics | simple apply integer | simple apply fp | simple apply extended
  | simple apply access | simple apply address | simple apply WeakMoves.action].
Lemma compute rc b idx d k o args : clean (rlet_lines rc b idx d k o args).
Proof. scan operations. Qed.
Lemma instruction rc b ei : clean (reinst_lines rc b ei).
Proof. scan ltac:(first [operations | simple apply compute]). all: destruct m; lines. Qed.
Lemma instructions rc b eis acc : clean acc -> clean (reinsts_lines_acc rc b eis acc).
Proof. revert acc. induction eis; intros acc C; cbn [reinsts_lines_acc]; scan ltac:(simple apply instruction). Qed.
Lemma jump rc from next ej : clean (rejump_lines rc from next ej).
Proof. scan ltac:(first [operations | simple apply results | simple apply words]). Qed.
Lemma blocks rc ebs acc : clean acc -> clean (reblocks_lines_acc rc ebs acc).
Proof. revert acc. induction ebs; intros acc C; cbn [reblocks_lines_acc]; scan ltac:(first [simple apply instructions | simple apply jump]). Qed.
