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

Lemma allocated_reads f pt :
  (forall n, In n (next_uses pt) -> needed f pt n) /\
  match pt with
  | Enter l from => forall b, find_block l (fn_blocks f) = Some b -> incoming b from (needed f pt)
  | Exec _ (Let _ P VaArgs _ :: _) _ => needed f pt va_snapshot
  | _ => True end.
Proof.
  split; [apply operand|]. destruct pt as [| |l [|i rest] j]; try exact I.
  - intros b B p d k ps n -> Ph L. eapply source; eauto.
  - destruct i; try exact I. destruct k; try exact I. destruct o; try exact I. apply snapshot.
Qed.

(** A compiler analysis can use a larger set at a cut, for example
    when a fused instruction needs all its operands at once. It covers
    every demand if it covers reads and propagates old names backwards. *)
Lemma needed_in f (kept : point -> name -> Prop) :
  (forall pt n, In n (next_uses pt) -> kept pt n) ->
  (forall l from b, find_block l (fn_blocks f) = Some b -> incoming b from (kept (Enter l from))) ->
  (forall l d args rest j, kept (Exec l (Let d P VaArgs args :: rest) j) va_snapshot) ->
  (forall D pt dst ds n, ready f D pt -> route f pt dst ds -> kept dst n ->
    ~ In n ds -> kept pt n) ->
  forall pt n, needed f pt n -> kept pt n.
Proof.
  intros Use Phi Va Back pt n Need. induction Need; eauto.
  eapply Phi; eauto.
Qed.

(** The first theorem excludes calls that suspend an IR frame. Calls
    to runtime helpers still have to preserve the live registers. *)
Lemma plain_at f D l i rest j : plain_function f = true ->
  ready f D (Exec l (i :: rest) j) -> plain_inst i = true.
Proof.
  unfold plain_function. intros Plain R. apply andb_true_iff in Plain as [_ Blocks].
  inversion R as [| |b k ins Find Reach Tail Bound Scope]; subst.
  apply forallb_forall with (x:=b) in Blocks; [|exact (proj1 (find_block_in _ _ _ Find))].
  unfold plain_block in Blocks. apply andb_true_iff in Blocks as [Body _].
  apply andb_true_iff in Body as [_ Body]. apply forallb_forall with (x:=i) in Body; auto.
  rewrite <- (firstn_skipn k (b_insts b)), Tail. apply in_or_app. right. now left.
Qed.

Lemma allocated_resume md f D l i rest j n : plain_module md -> In (IFunc f) md ->
  ready f D (Exec l (i::rest) j) ->
  (match i with Call _ _ _ | RawCall _ _ _ => True | _ => False end) ->
  needed f (Exec l rest j) n -> ~ In n (map fst (inst_temp_defs i)) ->
  spares (function_placement (module_symbols md) f) n scratch_home.
Proof.
  intros Plain M R Call. pose proof (plain_at _ _ _ _ _ _ (Plain f M) R) as P.
  destruct i; contradiction || discriminate.
Qed.
