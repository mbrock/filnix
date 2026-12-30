(** One file calls a function in another file with four pointers.
    We check what the function sees when it starts to run, after the
    adapter has copied those pointers. *)
From Stdlib Require Import List ZArith.
From Backend Require Import Amd64Compiled Regs Amd64AuditCompiler SelectCrossEdge PacketFixture PacketImage
  PacketStates PacketTrace PacketBodyCut PacketBody ImageEntering.
Import ListNotations.
Definition pieces := Eval vm_compute in match force_pieces (module_code_allocated other) with
  | Some os => os | None => [] end.
Lemma pair_entry : exists inner l, entering E W other pieces (addr B) (env B) child inner l 5 body_state.
Proof.
  destruct body_enter as (os & x & first & bs & st & fuel & b & resume & im & Code & Rest).
  assert (Same : force_pieces (module_code_allocated (program B)) = Some pieces) by (vm_compute; reflexivity).
  rewrite Same in Code. injection Code as <-.
  do 2 eexists. exists x,first,bs,st,fuel,b,resume,im. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Same|exact Rest].
Qed.
