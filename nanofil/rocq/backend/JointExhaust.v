(** The second run reaches the same adapter but cannot allocate the
    packet snapshot. The helper stops the machine before the variadic
    body, so neither the worker nor the leaf runs. We check the precise
    stop reason because a missing instruction rule also ends a replay. *)
From Stdlib Require Import List String.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File SelectCrossEdge FunctionImage
  JointFiles JointWorld JointReplay.
From Backend Require Joint JointInstance.

Example supplied : Joint.supplied_image -> JointInstance.safe false.
Proof. exact (JointInstance.instance false). Qed.

Example exhausted : exists log u l,
  reaches (files false) locate relocate root first log vi 47 u /\
  nth_error (code (files false vi)) 47 = Some l /\
  FunctionImage.step (files false) locate relocate vi 47 (fun _ => false) l u =
    Some (done (RuntimeStop promote_name Exhausted),u).
Proof.
  destruct (reached false 115 vi 47 _ (proj2 (proj2 (proj2 (prefix false))))) as (log & u & Run & _).
  exists log,u,(ins0 "call" (plt promote_name :: nil)). split; [exact Run|]. split; reflexivity.
Qed.
