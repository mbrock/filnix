(** A function can call a library while its own caller waits for it
    to return. We check that the linker can send that call through a
    library [[thunk]] or directly to a function in another file. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term.
From Backend Require Import Asm DirectControl Layout SelectCrossPair OverrideExample.
From Backend Require Ownership Resolution ResolutionControl ImageBuild ImageEnvironment
  DirectFrame SelectStubExample Placement SelectDriverExample Amd64AuditCompiler SelectRuntime.
From Backend Require LibrarySafety LibraryPolarity DirectManifest ImageLines.
Import ListNotations.
Local Open Scope Z_scope.

Definition strong H owners := LibrarySafety.checked (mixed_raw H) units views owners
  (Ownership.locate 2 mixed_points 0)
  (fun i => Resolution.resolve mixed_symbols patch (Ownership.number 2 i))
  (fun _ _ => None) (fun _ => LibraryPolarity.everything).
Example compiled H : DirectFrame.flat mixed_caller LibraryPolarity.everything = false /\
  strong H providers = true /\ strong H [] = false /\
  strong H [(SelectStubExample.inner,source_id)] = false.
Proof. vm_compute. repeat split. Qed.

(** The library call and a local [[getter]] share one listing. The
    getter returns from an initialization call to a label. The test
    offsets must select that label rather than the next instruction. *)
Definition source (_ : nat) := List.app SelectDriverExample.Getter.program mixed_caller.
Definition text := Eval vm_compute in Amd64AuditCompiler.output_lines (SelectDriverExample.build (source O)).
Definition listing (_ : nat) := text.
Fixpoint returns (ls : list line) (xs : ImageLines.rows) := match ls,xs with
  | Ins "call" _ _ :: Label _ :: ins :: rest, call :: (a,_) :: (b,_) :: tail =>
      call :: (a,true) :: (b,false) :: returns rest tail
  | _ :: rest, x :: tail => x :: returns rest tail
  | _,_ => [] end.
Definition points i := returns text (ResolutionControl.points listing i).
Example label_required : ImageLines.checked text (ResolutionControl.points listing O) = false /\
  ImageLines.checked text (points O) = true.
Proof. vm_compute. split; reflexivity. Qed.
Definition names i := (getter_symbol "inner",8194) :: (SelectStubExample.impl,8193) ::
  ResolutionControl.names listing i.
Definition node := ImageEnvironment.Row (TAtom "node") (Some O) []
  (ImageEnvironment.Data (SelectRuntime.Cache 10 20) false).
Definition table := ImageEnvironment.Table names [node] (fun _ _ n => n) (fun _ => None)
  (fun _ => false) (fun _ => []) 16.
Lemma accepted_one : ImageBuild.check table 0 source listing points 1 = true.
Proof. vm_compute. reflexivity. Qed.
Definition choose (_ : Fin.t 1) x := if Z.eqb x 8193 then Some SelectStubExample.impl else None.
Definition reader H := ImageBuild.files table 0 source listing points 1 accepted_one
  choose H (fun _ _ => None).
Definition rel := Resolution.resolve table (fun _ => []).
Example layout : Placement.check table 0 source listing points 1 ResolutionControl.same rel [] = true /\
  Resolution.check table 0 listing points 1 ResolutionControl.same (fun _ => []) choose = true.
Proof. vm_compute. split; reflexivity. Qed.
Definition linked H lib := LibrarySafety.checked (reader H) (fun _ => O) LibraryPolarity.one []
  (Ownership.locate 1 points 0) (fun i => rel (Ownership.number 1 i))
  (fun _ => lib) (fun _ => LibraryPolarity.everything).
Example library H : DirectManifest.providers_ok (reader H) (fun _ => O) LibraryPolarity.one [] = true /\
  linked H (LibraryPolarity.manifest 8193) = true /\ linked H (fun _ => None) = false /\
  linked H (LibraryPolarity.manifest 8194) = false.
Proof. vm_compute. repeat split. Qed.
