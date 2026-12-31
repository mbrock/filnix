(** A worker calls a function in its own file while it owns a local
    object. Another file exports the same function. We change the
    binding of the call and check which rule refuses each escape. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax.
From Nanofil Require IRNotation.
From Backend Require Import Asm Layout Regs Amd64Compiled Amd64AuditCompiler ImageEnvironment
  SelectDriver SelectFamilies FunctionImage.
From Backend Require ResolutionControl ImageBuild Placement Resolution Ownership Joint ImageViews
  JointFiles JointWorld SelectStubGetter ImageLocalBindings ImageFold.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Module Body.
Import IRNotation.
Definition weak := ir_fn{ "weak" "leaf"() -> RVoid { @"entry": => ret void } }.
End Body.
Definition src f (i:nat) := if Nat.eqb i 0 then [IFunc JointFiles.Body.worker;IFunc f] else [IFunc JointFiles.Body.leaf].
Definition text f i := match force_pieces (module_code_allocated (src f i)) with
  | Some out => output_lines out | None => [] end.
Definition a := @Fin.F1 1.
Definition b := @Fin.FS 1 Fin.F1.
Definition V := @ImageViews.constant 2 (JointFiles.world JointWorld.history JointWorld.permission JointWorld.borrowing).
Definition providers := [(TAtom "leaf",b)].
Definition impl := impl_symbol 1 "leaf".
Definition issued md l := existsb (fun x => existsb (fun y => if ImageFold.line_dec y l then true else false)
  (emitted x)) (items md).

Section Pair.
Variable f : func.
Let lines := text f.
Let pts := ResolutionControl.points lines.
Let tab := ResolutionControl.symbols lines.
Definition accepted := ImageBuild.check tab 0 (src f) lines pts 2.
Hypothesis ok : accepted = true.
Let raw := ImageBuild.files tab 0 (src f) lines pts 2 ok (fun _ _ => None) (JointFiles.runtime true) (fun _ _ => None).
Let locate := Ownership.locate 2 pts 0.
Definition test target (patch:bool) :=
  let rows i := match symbol tab 1 impl with
    | Some dst => if patch && Nat.eqb i 0 then [(target,dst)] else [] | None => [] end in
  let rel := Resolution.resolve tab rows in let relocate i := rel (Ownership.number 2 i) in
  let op := ins0 "call" [sym target] in
  (issued (src f O) op,
   Placement.check tab 0 (src f) lines pts 2 ResolutionControl.same rel [],
   Resolution.check tab 0 lines pts 2 ResolutionControl.same rows (fun _ _ => None),
   Joint.JointChecked raw (fun _ => O) V providers locate relocate (fun _ _ => None) (fun _ _ => false) (Fin.eqb b),
   foreign raw locate relocate a op JointFiles.s).
End Pair.

(** The linker may replace the weak entry. Selection refuses the call:
    it names a [[thunk]], but the caller already defines the function. *)
Lemma weak_build : accepted Body.weak = true. Proof. vm_compute. reflexivity. Qed.
Example weak_refused : let md := src Body.weak O in
  test Body.weak weak_build "pizlonatedFI1_leaf" true = (true,true,true,false,Some (b,5%nat)) /\
  existsb (fam_call_for true md) (items md) = false /\
  SelectStubGetter.external md (text Body.weak O) Plan.RefStrong (TAtom "leaf") = false /\
  existsb (Joint.outside md) (items md) = false.
Proof. vm_compute. repeat split. Qed.

(** The strong call passes the local line check. Only symbol resolution
    refuses the patch that sends it to the other file. *)
Lemma strong_build : accepted JointFiles.Body.leaf = true. Proof. vm_compute. reflexivity. Qed.
Example strong_refused : let f := JointFiles.Body.leaf in let md := src f O in
  existsb (fun x => fam_call_for true md x &&
    forallb (ImageLocalBindings.local_line (text f O)) (emitted x)) (items md) = true /\
  test f strong_build impl true = (true,true,false,true,Some (b,5%nat)) /\
  test f strong_build impl false = (true,true,true,true,None).
Proof. vm_compute. repeat split. Qed.
Print Assumptions weak_refused.
Print Assumptions strong_refused.
