(** We check each file for the instructions it contains. The caller
    uses the same instruction proofs before a call and after it
    returns. The linker's choice affects which calls leave the file. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Semantics.
From Backend Require ImageViews.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler
  Amd64Compiled Gimso SelectRuntime SelectDriver SelectRouting SelectCrossEdge FunctionImage
  FileCuts ImageDriver ImagePolicy ImageOpcode ImageRoutes ImageArms.
From Backend Require Regs OpenIR LinkedIR SelectFamilies SelectScope.

(** A proof about the emitted groups must use the same addresses
    as the image. We keep the groups until we have checked every row
    and then use their concatenation as the file's listing. *)
Inductive supplied (E : OpenIR.effect) (w : world) (md : Syntax.module) (ge : genv)
    (rt : linkage) (c : function_call) : forall {lines} (a : addresses rt lines), routing a -> Prop :=
| supply os (a : addresses rt (output_lines os)) (mode : routing a) (s : func -> bool) :
    force_pieces (Regs.module_code_allocated md) = Some os ->
    s (call_function c) = true -> SelectScope.covered_on SelectFamilies.family md s ->
    SelectFamilies.channel_on (OutsideStep:=E) w md os a ge false mode (fun d => d = c) s ->
    Forall (SelectFamilies.row (OutsideStep:=E) w md os a ge false mode (fun d => d = c)) (SelectFamilies.present_for md false false s) ->
    supplied E w md ge rt c a mode.

Lemma start_file E w md ge rt c lines (a : addresses rt lines) mode :
  supplied E w md ge rt c a mode -> validated md ->
  compiles_to_amd64 md lines -> environment_of md rt ge -> honest w rt -> ready w md c ->
  returns_outside a c -> services mode w md c -> started E w md ge a (policy_of mode) c.
Proof.
  intros [os addr mode' s Built Active Covered Channel Rows] Valid (_ & _ & _ & Unique) Env Honest Ready Outside Sites.
  exact (ImageDriver.start E w md ge os addr mode' c s Valid Covered Built Unique Env
    Honest Ready Active Outside Sites Channel Rows).
Qed.

Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable unit_of : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Hypothesis Linked : image_linked files locate unit_of relocate.
Hypothesis Services : services_at files locate V i.
Let A := files i.
Let w := ImageViews.active_world V i D.
Let E := LinkedIR.E_link L.

Definition mode := ImageRun (addr A) (policy files locate unit_of relocate w L i) (fun x => locate x = None)
  (ImagePolicy.extend files locate unit_of relocate w L i) (ImageOpcode.ordinary files locate relocate i)
  (ImageRoutes.runtime files locate unit_of relocate V i Linked Services).

Theorem four : built A -> entry files locate relocate w i c -> ready w (program A) c ->
  supplied E w (program A) (env A) (rt A) c (addr A) mode ->
  exists inv, direct_cut files locate unit_of relocate V L i D c inv /\
    thunk_cut files locate relocate V L i D c inv /\
    getter_cut files locate relocate V i D c inv /\ inside_cut files locate relocate V L i D c inv.
Proof.
  intros Good (Honest & _ & Outside & Sites) Ready Rows.
  destruct Good as [Valid [Covered [Built Env]]].
  destruct (start_file _ _ _ _ _ _ _ _ _ Rows Valid Built Env Honest Ready Outside
    (ImagePolicy.sites files locate relocate w i c Sites)) as (cut & state & Seed & Restart).
  exists (ImageArms.inv files locate unit_of relocate V L i D c cut state). split.
  - apply ImageArms.direct; [exact Restart|exact (redirect files locate unit_of relocate i Linked)].
  - split; [now apply ImageArms.thunk|]. split.
    + now apply ImageArms.getter.
    + apply ImageArms.inside; [exact Restart|exact Linked| |exact Ready|exact Seed].
      exact (conj Valid (conj Covered (conj Built Env))).
Qed.
End Image.
