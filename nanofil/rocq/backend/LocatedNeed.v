(** The register checker works backwards from uses to definitions.
    We do the same on the IR, where each instruction still has its
    own program point. This gives the smallest set of names that the
    compiler must protect, including at points inside a fused pair. *)

From Stdlib Require Import List Bool.
From Nanofil Require Import Term Syntax Semantics Validate Walk.
From Backend Require Import Abi Amd64StaticUsesLines Located LocatedAllocation LocatedLive.
Import ListNotations.

(** A [[phi]] reads only the operand on the incoming edge. A call
    carries the old names directly to its return point, except for
    the names it defines. The backward rule follows only routes for
    which the simulation asks the layout to preserve those names. *)
Inductive needed (f : func) : point -> name -> Prop :=
| operand pt n : In n (next_uses pt) -> needed f pt n
| source l p b d k pairs n : find_block l (fn_blocks f) = Some b ->
    In (Phi d k pairs) (b_phis b) -> lookup p pairs = Some (Tmp n) ->
    needed f (Enter l (Some p)) n
| snapshot l d args rest j : needed f (Exec l (Let d P VaArgs args :: rest) j) va_snapshot
| carry D pt dst ds n : ready f D pt -> route f pt dst ds ->
    needed f dst n -> ~ In n ds -> needed f pt n.

(** Placement changes the cells that hold each [[temporary]], even
    when the compiler gives up and uses ghosts. It never changes the
    list of names and classes that the simulation reads. *)
Lemma allocated_inventory sy f :
  pm_temps (lo_place (allocated_layout sy) f) = function_temps f.
Proof.
  cbn [allocated_layout lo_place]. unfold function_placement.
  destruct (lower_function sy f) as [pl|]; [destruct (allocated_context sy f pl)|]; reflexivity.
Qed.
