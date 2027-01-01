(** A function returns an integer with a nonzero high half. Its caller
    asks for a 32-bit result through a function pointer. The signature
    comparison selects the fast entry, so the caller itself must keep
    only the low half. *)

From Stdlib Require Import List String Bool ZArith Lia Relations Relation_Operators Operators_Properties.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Regs Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64File
  Amd64Machine Amd64Word Amd64Procedure Gimso SelectRep SelectDriver SelectFamilies.
From Backend Require SelectLibrary SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Source.
Import IRNotation.
Definition caller k := ir_fn{ "export" "outer"() -> (RClass k) {
  @"entry": %"p" : P = Copy $"inner"; %"q" : F = CheckFunction %"p";
    rawcall %"x" : k = %"q"() => ret %"x"
} }.
Definition target k := ir_fn{ "local" "inner"() -> (RClass k) {
  @"entry": => ret #4294967303
} }.
Definition file k t := [IFunc (caller k); IFunc (target t)].
End Source.
Import Source.

Definition md := file W L.
Definition ge := let n := fn_name (target L) in mkGenv md [(n,mkPtr 4096 (Fn n))] (fun _ _ => None).
Definition closed : OpenIR.effect := fun _ _ _ _ _ _ => False.

Example narrow : validated md /\ existsb (fam_fast md) (items md) = true /\ covered family md.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - intros f [E|[E|[]]]; injection E as <-; reflexivity.
  - split; [|vm_compute; reflexivity]. intros f pl rc bs b i [E|[E|[]]]; injection E as <-;
      intros _ _ _ [<-|[]] InI; repeat destruct InI as [<-|InI]; try contradiction; exact I.
Qed.

Example reverse : validated (file L W) /\ existsb (fam_fast (file L W)) (items (file L W)) = true.
Proof. vm_compute. split; reflexivity. Qed.

Fixpoint evaluate (n : nat) c := match n with
  | O => None
  | S n => match step ge c with Next d => evaluate n d | Done o => Some o | _ => None end
  end.

Lemma unique c d o r : OpenIR.open_reachable closed ge c d -> final ge d o ->
  forall n, evaluate n c = Some r -> o = r.
Proof.
  intros Run End. apply clos_rt_rt1n in Run. unfold final in End.
  induction Run; intros [|n] Value; try discriminate; cbn [evaluate] in Value.
  - rewrite End in Value. congruence.
  - inversion H; subst; [|contradiction]. inversion H0; subst; rewrite H1 in Value; [eauto|discriminate].
Qed.

(** The high word is one and the low word is seven. Every normal
    return from the compiled caller must leave seven in RDX. *)
Example low_word : exists code, compiles_to_amd64 md code /\
  forall w imports rt (a : line_addresses rt code) symbol m s pc v,
    let c := mkFunctionCall symbol (caller W) [] m s in
    SelectRuntime.honest w rt -> environment_of md rt ge -> SelectLibrary.links closed w imports rt code a md ge ->
    prepared (SelectRuntime.ready w) md a c -> sites w rt code a md c ->
    amd64_stops a c (Procedure (Returned pc)) v -> get_reg S64 RDX v = 7.
Proof.
  set (code := match force_pieces (module_code_allocated md) with Some os => output_lines os | None => [] end).
  assert (Built : compiles_to_amd64 md code) by (eexists; vm_compute; easy).
  exists code. split; [exact Built|]. intros w imports rt a symbol m s pc v c Honest Env Links Ready Sites Stop.
  destruct narrow as [Valid [_ Covered]].
  destruct (outcomes closed w imports md code ltac:(intro Needed; discriminate) Valid Covered Built rt a ge c _ v Honest Env Links Ready Sites Stop)
    as [(o & mem & (fr & fuel & last & Start & Neg & Run & End & _) & _ & (K & ro & arrays & _ & Regs) & _)
       |[[Bad|Bad]|Bad]]; [|discriminate Bad|discriminate Bad|exact (False_rect _ Bad)].
  assert (Value : o = Ret (WInt 7)).
  { refine (unique _ _ _ _ Run End 7%nat _). destruct fuel as [|p|p]; try lia.
    vm_compute in Start. injection Start as <-. reflexivity. }
  subst o. exact (proj2 Regs).
Qed.
