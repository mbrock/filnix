(** A caller can read a pointer from a live object after another
    object has been freed. The check protects the read of the slot.
    It does not check the lifetime of the object the pointer names. *)

From Stdlib Require Import List String ZArith Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Gimso SelectFramedCall.
Import ListNotations Redirect.
Local Open Scope Z_scope.

Module LoadFreed.
Import IRNotation.
Definition reader := ir_fn{ "export" "reader"(P %"box") -> RVoid {
  @"entry": %"a" : A = (Check 0 8 Read 8) %"box";
    %"p" : P = (RawLoadPointer 0 load_effects) %"a";
    call void $"inner"(P %"p") => ret void
} }.
Definition ge := mkGenv [IFunc reader; IFunc inner] [] (fun _ _ => None).
Definition heap := mkMem (fun x => if x =? 128 then 64 else 0)
  [mkRegion (Oid 128 O) 136 Heap Live; mkRegion (Oid 64 O) 64 Heap Freed]
  (fun x => if x =? 128 then Obj (Oid 64 O) else CNone) (fun _ => None).
End LoadFreed.
Import LoadFreed.

(** The caller enters the block, checks the box, reads its pointer and
    calls the second function. The IR keeps the original [[capability]].
    Only the machine can redirect the [[lower]] to the free singleton. *)
Example loaded_argument : validated (ge_module ge) /\ exists first last caller,
  call_frame reader [WPtr (mkPtr 128 (Obj (Oid 128 O)))] = Some first /\
  call_frame inner xs = Some last /\
  reachable ge (mkConfig first [] heap (-1)) (mkConfig last [caller] heap (-2)).
Proof.
  split; [vm_compute; reflexivity|]. eexists. eexists. eexists.
  split; [reflexivity|]. split; [reflexivity|]. unfold reachable.
  do 3 (eapply rt_trans; [apply rt_step,step_next; reflexivity|]). apply rt_step,step_next. reflexivity.
Qed.
