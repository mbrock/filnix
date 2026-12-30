(** The leaf needs no assumption about its particular arguments.
    We supply the same rows for every invocation of its entry. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Layout Regs Amd64File Amd64Compiled Amd64AuditCompiler
  Gimso SelectRuntime SelectDriver SelectTerms SelectRouting SelectFamilies SelectCrossEdge
  SelectStubExample SelectLinkExample SelectCrossRun SelectCrossImage SelectCrossExample
  SelectCrossPair FunctionImage OverrideExample ImageSelection OverrideRows.
From Backend Require SelectScope OpenIR.
Import ListNotations.

Definition pieces m := match force_pieces (module_code_allocated m) with Some os => os | None => [] end.

Lemma leaf (E : OpenIR.effect) w c (r : routing target) : honest w callee_rt ->
  (forall name v, stays r (label name) v) -> supplied E w dst leaf_env callee_rt c target r.
Proof.
  intros Honest Labels. destruct (files_good leaf_id) as (Valid & Cover & (_ & _ & _ & Unique) & Env).
  refine (supply E w dst leaf_env callee_rt c (pieces dst) target r (fun _ => true) eq_refl eq_refl
    (proj2 (SelectScope.whole _ _) Cover) _ _).
  - refine (channel E w dst leaf_env (pieces dst) target r c eq_refl Honest eq_refl Valid
      (proj1 Cover) (proj1 (proj2 Cover)) Unique Env _).
    intros f [Eq|[]]. injection Eq as <-. intros b i [<-|[]] Bad. contradiction.
  - change (Forall (SelectFamilies.row (OutsideStep:=E) w dst (pieces dst) target leaf_env false r (fun d => d = c)) [fam_entry]).
    constructor; [exact (entry E w dst leaf_env (pieces dst) target r c eq_refl Honest eq_refl Labels)|constructor].
Qed.

Definition task E (r : routing caller) := SelectFamilies.row (OutsideStep:=E) shared md (pieces md) caller
  SelectStubExample.env false r (fun d => d = call).

Lemma source E (r : routing caller) : (forall name v, stays r (label name) v) ->
  task E r fam_branch -> task E r (fam_outside md) ->
  supplied E shared md SelectStubExample.env caller_rt call caller r.
Proof.
  intros Labels Branch Outside. destruct (files_good source_id) as (Valid & Cover & (_ & _ & _ & Unique) & Env).
  pose proof (runtime_ok caller_rt (or_introl eq_refl)) as Honest.
  refine (supply E shared md SelectStubExample.env caller_rt call (pieces md) caller r (fun _ => true) eq_refl eq_refl
    (proj2 (SelectScope.whole _ _) Cover) _ _).
  - refine (channel E shared md SelectStubExample.env (pieces md) caller r call eq_refl Honest eq_refl Valid
      (proj1 Cover) (proj1 (proj2 Cover)) Unique Env _).
    intros f [Eq|[]]. injection Eq as <-. intros b i [<-|[<-|[<-|[]]]] Bad; try contradiction.
    destruct Bad as [<-|[]]. reflexivity.
  - change (Forall (task E r) [fam_entry; fam_jump; fam_branch; fam_outside md]).
    constructor; [exact (entry E shared md SelectStubExample.env (pieces md) caller r call eq_refl Honest eq_refl Labels)|].
    constructor; [exact (jump E shared md SelectStubExample.env (pieces md) caller r call eq_refl)|].
    constructor; [exact Branch|]. constructor; [exact Outside|constructor].
Qed.
