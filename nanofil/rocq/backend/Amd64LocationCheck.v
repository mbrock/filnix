(** We combine the procedure's safety check with a
    list of claims about where the compiler left live
    pointers. A claim refers to one line in the emitted
    function. Several pointers can share the same line.

    The checker accepts a table from any source.
    The examples use the existing inference pass to
    propose one. Both cases check every control flow
    edge and every requested location. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Machine
  Amd64Flow Amd64LoopAttempt Amd64StaticUsesLines Amd64NativeReuseSetup
  Amd64AuditWorld Amd64AuditClaims Amd64AuditControl Amd64AuditCheck
  Amd64AuditABIRun Amd64AuditOperand Amd64AuditInterface Amd64Location
  Amd64LocationChoice Amd64LocationAgreement Amd64LocationSetup.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The certificate

    Each requested line comes with a list of hints.
    The table proves the register and slot equations
    at those lines. The procedure check also covers
    lines for which no hint was requested. *)

Definition location_sites := list (nat * list location_hint).

Definition check_sites f pl rc table (sites : location_sites) :=
  forallb (fun site => forallb (check_hint f pl rc table (fst site)) (snd site)) sites.

Definition check_locations f pl rc code table sites :=
  let spec := from_plan pl (rc_cx rc) in
  abi_table (bounds spec) code (symbol spec) (context spec) table &&
  check_sites f pl rc table sites.

Definition verified_sites f pl rc code (sites : location_sites) :=
  let spec := from_plan pl (rc_cx rc) in
  procedure_abi (bounds spec) code (symbol spec) /\
  forall pc hints, In (pc,hints) sites ->
  forall w rt hs, well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  forall n v, arrives rt hs (symbol spec) code (initial w) n pc v ->
    location_agreement f pl rc hints w v.

Theorem check_locations_sound sy f pl rc code table sites :
  lower_function sy f = Some pl ->
  function_code_allocated sy f pl = Some code ->
  allocated_context sy f pl = Some rc ->
  check_locations f pl rc code table sites = true ->
  verified_sites f pl rc code sites.
Proof.
  intros Lower Emit Context Checked.
  apply andb_true_iff in Checked as [ABI Sites].
  unfold check_sites in Sites. rewrite forallb_forall in Sites.
  split; [exact (abi_table_sound _ _ _ _ _ ABI)|].
  intros pc hints Member.
  exact (compiled_locations sy f pl code rc table pc hints Lower Emit Context
    (abi_location_table _ _ _ _ _ ABI) (Sites _ Member)).
Qed.

Lemma verified_measurement f pl rc code sites pc hints h :
  let spec := from_plan pl (rc_cx rc) in
  verified_sites f pl rc code sites -> In (pc,hints) sites -> In h hints ->
  forall w rt hs, well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
    measured_at rt hs (symbol spec) code pc f pl rc (bounds spec) w h.
Proof.
  intros spec [_ Visits] Site Member w rt hs Layout Poll n v Here.
  exact (proj1 (Visits _ _ Site _ _ _ Layout Poll _ _ Here) _ Member).
Qed.

(** ## Trying the checker on a function

    We select the allocator and the same typed entry
    that the compiler uses. We leave the stack fallback
    for setjmp and buffered returns outside this test. *)

Definition location_proposal rounds pl rc code :=
  let spec := from_plan pl (rc_cx rc) in
  infer_table rounds code (symbol spec) starts weaker
    (abi_transfer (bounds spec) code (context spec)) common.

Definition emit_locations rounds sy f sites :=
  if setjmp_func f then None else
  match lower_function sy f with
  | Some pl =>
      match pl_return pl,allocated_context sy f pl,function_code_allocated sy f pl with
      | Registers,Some rc,Some code =>
          let table := location_proposal rounds pl rc code in
          if check_locations f pl rc code table sites then Some code else None
      | _,_,_ => None
      end
  | None => None
  end.

Theorem emit_locations_sound rounds sy f sites code :
  emit_locations rounds sy f sites = Some code ->
  item_code_allocated sy (IFunc f) = Some code /\
  exists pl rc, lower_function sy f = Some pl /\
    function_code_allocated sy f pl = Some code /\
    allocated_context sy f pl = Some rc /\
    function_interface sy f = Some (from_plan pl (rc_cx rc)) /\
    verified_sites f pl rc code sites.
Proof.
  unfold emit_locations.
  destruct (setjmp_func f) eqn:Stack; [discriminate|].
  destruct (lower_function _ _) as [pl|] eqn:Lower; [|discriminate].
  destruct (pl_return pl) eqn:Ret; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:Context; [|discriminate].
  destruct (function_code_allocated _ _ _) as [body|] eqn:Emit; [|discriminate].
  destruct (check_locations _ _ _ _ _ _) eqn:Checked; [|discriminate].
  intro Success. injection Success as <-. split.
  - cbn [item_code_allocated]. rewrite Lower. cbn. now rewrite Stack.
  - exists pl,rc. split; [reflexivity|]. split; [exact Emit|]. split; [exact Context|].
    split.
    + unfold function_interface, selected_emitter. now rewrite Lower, Ret, Stack, Context.
    + exact (check_locations_sound _ _ _ _ _ _ _ Lower Emit Context Checked).
Qed.
