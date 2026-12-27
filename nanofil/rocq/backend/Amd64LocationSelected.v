(** A compiler can reuse a procedure table for a whole
    family of functions. We ask it to check the location
    hints against the selected context each time. The
    register map and frame can depend on the input even
    when the table stays the same. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Machine
  Amd64Flow Amd64LoopAttempt Amd64StaticUsesLines Amd64NativeReuseSetup
  Amd64AuditWorld Amd64AuditClaims Amd64AuditControl Amd64AuditCheck
  Amd64AuditABIRun Amd64AuditOperand Amd64AuditInterface Amd64Location
  Amd64LocationChoice Amd64LocationAgreement Amd64LocationCheck.
Import ListNotations.
Local Open Scope list_scope.

(** ## Checking compiler choices separately

    We allow an extra test on the selected context.
    For example, the compiler can check that a particular
    line starts the reload of a named temporary. *)

Definition selected_claims sy f table sites (test : rctx -> bool) :=
  match lower_function sy f with
  | Some pl =>
      match allocated_context sy f pl with
      | Some rc => test rc && check_sites f pl rc table sites
      | None => false
      end
  | None => false
  end.

Local Lemma split_caller (a b : call_bounds) (x y : string) :
  Some (a,x) = Some (b,y) -> a = b /\ x = y.
Proof. intro Eq. injection Eq as -> ->. now split. Qed.

Theorem selected_claims_sound sy f code table sites test a entry cx :
  setjmp_func f = false ->
  item_code_allocated sy (IFunc f) = Some code ->
  option_map (fun spec => (bounds spec,symbol spec)) (function_interface sy f) = Some (a,entry) ->
  selected_claims sy f table sites test = true ->
  abi_table a code entry cx table = true ->
  exists pl rc, lower_function sy f = Some pl /\
    function_code_allocated sy f pl = Some code /\
    allocated_context sy f pl = Some rc /\
    bounds (from_plan pl (rc_cx rc)) = a /\ symbol (from_plan pl (rc_cx rc)) = entry /\
    test rc = true /\ verified_sites f pl rc code sites.
Proof.
  intros Regular Emit Caller Hints Checked.
  unfold selected_claims in Hints.
  unfold item_code_allocated in Emit.
  unfold function_interface, selected_emitter in Caller.
  destruct (lower_function _ _) as [pl|] eqn:Lower; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:Context; [|discriminate].
  destruct (pl_return pl) eqn:Return; [|discriminate].
  rewrite Regular in Caller. cbn [option_map reuse_context] in Caller.
  destruct (split_caller _ _ _ _ Caller) as [Bounds Entry].
  cbn in Emit. rewrite Regular in Emit.
  apply andb_true_iff in Hints as [Steps Sites].
  exists pl,rc. split; [reflexivity|]. split; [exact Emit|]. split; [exact Context|].
  split; [exact Bounds|]. split; [exact Entry|]. split; [exact Steps|].
  split.
  - rewrite Bounds, Entry. exact (abi_table_sound _ _ _ _ _ Checked).
  - intros pc hints Member. unfold check_sites in Sites. rewrite forallb_forall in Sites.
    refine (compiled_locations sy f pl code rc table pc hints Lower Emit Context _ (Sites _ Member)).
    rewrite Bounds, Entry. exact (abi_location_table _ _ _ _ _ Checked).
Qed.
