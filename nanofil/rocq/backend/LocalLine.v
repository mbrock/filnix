(** A call to a local label stays in the file only if the linker
    cannot replace that label. We use the checked instruction and
    the absence of a weak declaration to rule out replacement. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Plan Layout Amd64ProcedureLoop Amd64File SelectCrossEdge FunctionImage SelectDriver SelectFamilies SelectRouting ImageLocalBindings.
From Backend Require ImagePolicy ImageLibrary SelectRun Joint SelectInvoke SelectStubGetter SelectOutsideForm.
Import ListNotations.
Local Open Scope string_scope.

Section Local.
Context {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable i : id.
Let A := files i.
Lemma certified {rt ls} {a : addresses rt ls} (mode:routing a) x :
  image_linked files locate units relocate ->
  SelectRun.leaves (policy_of mode) = ImagePolicy.leaves files locate relocate i ->
  forallb (local_line (code A)) (emitted x) = true -> stays_on mode (emitted x).
Proof.
  intros Linked Policy Lines l Member u. apply forallb_forall with (x:=l) in Lines; [|exact Member].
  destruct l as [| |op suf args|]; try discriminate. unfold local_line in Lines.
  destruct (String.eqb_spec op "call") as [->|Other]; [|now apply ordinary_here].
  destruct suf, args as [|arg tail]; try discriminate.
  destruct arg; try discriminate. destruct e as [[z|name]|]; try discriminate.
  destruct tail; [|discriminate]. destruct (label_pc _ _) as [p|] eqn:Label; [|discriminate].
  rewrite andb_true_iff,Nat.ltb_lt,negb_true_iff in Lines. destruct Lines as [Range Strong].
  assert (No : ~ In (Dir (DWeak (LSym name))) (code A)).
  { intro Hit. assert (Found : existsb (weak name) (code A) = true).
    { apply existsb_exists. exists (Dir (DWeak (LSym name))). split; [exact Hit|apply String.eqb_refl]. }
    congruence. }
  unfold stays. rewrite Policy. exact (ImageLibrary.direct_here files locate i units relocate name p u Linked
    (no_override files units i _ No) (no_outside files locate units relocate i _ No) Label Range).
Qed.
End Local.
