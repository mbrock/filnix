(** A file can call a function that another file exports under the
    same name as a local routine. We follow the address the linker
    chose for that call. Calls to runtime helpers stay in the file
    because their names cannot match an exported getter. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require ImageViews.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditDecode Gimso SelectTerms SelectRep SelectRuntime
  SelectCrossEdge FunctionImage FileCuts ImagePolicy.
From Backend Require SelectRun SelectRouting SelectExternal LinkedIR.
Import ListNotations.
Local Open Scope string_scope.

Section Routes.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable unit_of : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @ImageViews.views count.
Variable i : id.
Let A := files i.
Hypothesis Linked : image_linked files locate unit_of relocate.

Lemma redirect l u name j q : helper_form l = ins0 "call" [plt name] ->
  overrides files unit_of i name j q -> foreign files locate relocate i l u = Some (j,q).
Proof.
  intros Form Over. destruct (proj1 Linked i name) as [(k & p & _ & Unique & Link & Only)|[[None _]|(x & a & key & _ & None & _)]].
  3: { exact (False_rect _ (None j q Over)). }
  2: { exact (False_rect _ (None j q Over)). }
  destruct (Only _ _ Over) as [-> ->]. destruct Over as (Diff & _ & [a [_ [_ Label]]] & _).
  destruct Unique as [Found Alone]. unfold foreign,destination,file_decode,local_call. rewrite Form.
  cbn [ins0 plt]. rewrite Label,Link. unfold lookup. rewrite (Alone i (not_eq_sym Diff)),Found.
  destruct (Fin.eq_dec i k); [contradiction|reflexivity].
Qed.

Lemma runtime : services_at files locate V i -> forall p name u,
  nth_error (code A) p = Some (ins0 "call" [plt name]) -> label_pc (code A) name = None ->
  SelectExternal.runtime_name name = true -> leaves files locate relocate i (ins0 "call" [plt name]) u = false.
Proof.
  intros Services p name u At NoLabel Runtime.
  destruct (proj1 Linked i name) as [(j & q & (_ & _ & [a [_ [_ Label]]] & _) & _)|[[_ Link]|(x & a & key & (_ & _ & Label) & _)]].
  3: { unfold A in NoLabel. congruence. }
  { unfold A in NoLabel. congruence. }
  destruct (Services _ name (nth_error_In _ _ At) NoLabel eq_refl) as [Outside|(j & q & n & Eq & _)].
  2: { subst name. discriminate Runtime. }
  unfold leaves,foreign,destination,file_decode,outside_call. fold A.
  cbn [helper_form ins0 plt]. rewrite NoLabel.
  change (local_call (code A) (ins0 "call" [plt name]) = None) in NoLabel. rewrite NoLabel.
  cbn [extra_decode helper_form ins0 plt].
  destruct (reporter_reason name); [|destruct (String.eqb name "_setjmp")]; cbn [option_map].
  3: destruct (audit_decode (ins0 "call" [plt name])); cbn [option_map].
  all: rewrite Link; destruct (symbol_address (rt (files i)) name) as [x|]; [|reflexivity].
  all: unfold lookup; rewrite (Outside x eq_refl); destruct (line_at (addr (files i)) x); [|reflexivity].
  all: destruct (Fin.eq_dec i i); [reflexivity|contradiction].
Qed.
End Routes.
