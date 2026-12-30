(** A function can call a library while its own caller waits for it
    to return. We check that the linker can send that call through a
    library [[thunk]] or directly to a function in another file. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm DirectControl Layout SelectCrossPair OverrideExample.
From Backend Require Ownership Resolution ResolutionControl ImageBuild ImageEnvironment
  DirectFrame SelectStubExample Placement SelectDriverExample Amd64AuditCompiler SelectRuntime.
From Backend Require LibrarySafety LibraryPolarity DirectManifest ImageLines.
From Backend Require SelectFree SelectFreeExample LibraryMixed ImageViews.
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

(** The first file calls free directly. In the second file a local
    function calls the same code. Both need the library registration,
    and each must reach its own [[thunk]]. *)
Definition free_body i := if Nat.eqb i 0 then SelectFreeExample.md else IFunc root :: SelectFreeExample.md.
Definition free_text i := Amd64AuditCompiler.output_lines (SelectDriverExample.build (free_body i)).
Definition free_points := ResolutionControl.points free_text.
Definition free_table := ImageEnvironment.Table (fun i => (getter_symbol "free",8194) :: (SelectFree.implementation,8193) ::
  ResolutionControl.names free_text i) [] (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 16.
Lemma free_built : ImageBuild.check free_table 0 free_body free_text free_points 2 = true.
Proof. vm_compute. reflexivity. Qed.
Definition free_files := ImageBuild.files free_table 0 free_body free_text free_points 2 free_built
  (fun _ x => if Z.eqb x 8193 then Some SelectFree.implementation else None) ImageBuild.inert (fun _ _ => None).
Definition free_check owners entry rel := LibrarySafety.checked free_files (Ownership.number 2)
  (ImageViews.constant SelectFreeExample.model) owners (Ownership.locate 2 free_points 0)
  (fun i => rel (Ownership.number 2 i)) (fun _ n => if term_eqb n free_name then entry else None) (fun _ _ => true).
Definition free_spec dst := Some (LibraryMixed.Spec 1065 8194 dst RVoid [P]).
Example registered : let rel := ImageEnvironment.symbol free_table in
  DirectFrame.flat (free_body 0%nat) (fun _ => true) = true /\ DirectFrame.flat (free_body 1%nat) (fun _ => true) = false /\
  free_check [] (free_spec 8193) rel = true /\ free_check [] None rel = false /\
  free_check [(free_name,source_id)] (free_spec 8193) rel = false /\
  free_check [] (free_spec 8194) rel = false /\ free_check [] (free_spec 8193) (fun _ _ => Some 8193) = false.
Proof. vm_compute. repeat split. Qed.

(** The worker returns a value through a local cell. If it makes
    another call before returning, the caller would have to preserve
    the cell across that call. The nested check refuses that case. *)
From Nanofil Require IRNotation.
From Backend Require SelectLibraryExample SelectCrossEdge Amd64Flow Amd64File.
Module Cells.
Import IRNotation.
Definition wrapper := ir_fn{ "export" "wrapper"(W %"x") -> (RClass W) {
  @"start": call %"y" : W = $"work"(W %"x") => ret %"y"
} }.
Definition worker := ir_fn{ "local" "work"(W %"x") -> (RClass W) {
  @"start": alloca "cell" 4;
    %"write" : A = (CheckLocal (TAtom "cell") 0 4 Write 4);
    store Ww [%"write" + 0] <- %"x";
    %"read" : A = (CheckLocal (TAtom "cell") 0 4 Read 4);
    %"r" : W = (RawLoad (LdNarrow Sw) 0) %"read" => ret %"r"
} }.
Definition forwarding := ir_fn{ "local" "work"(W %"x") -> (RClass W) {
  @"start": alloca "cell" 4;
    call %"r" : W = $"finish"(W %"x") => ret %"r"
} }.
Definition finish := ir_fn{ "local" "finish"(W %"x") -> (RClass W) {
  @"start": => ret %"x"
} }.
Definition source (extra : bool) := IFunc wrapper ::
  (if extra then [IFunc forwarding; IFunc finish] else [IFunc worker]).
Definition text extra := Amd64AuditCompiler.output_lines (SelectDriverExample.build (source extra)).
Definition link extra := SelectLibraryExample.link_for (text extra) SelectLibraryExample.helper
  ltac:(destruct extra; reflexivity) ltac:(destruct extra; reflexivity).
Definition check extra := let md := source extra in let ls := text extra in
  let rt := SelectLibraryExample.runtime ls SelectLibraryExample.helper in
  let file := SelectCrossEdge.File md ls rt (link extra) (mkGenv md [] Memory.free_res) (fun _ => None) in
  LibrarySafety.checked (fun _ => file) (fun _ => O) LibraryPolarity.one []
    (fun x => option_map (fun p => (Fin.F1,p)) (Amd64File.line_at (link extra) x))
    (fun _ => Amd64Flow.symbol_address rt) (fun _ _ => None) (fun _ _ => true).
End Cells.
Lemma cells_built extra : ImageBuild.replay (Cells.source extra) (Cells.text extra) = true.
Proof. destruct extra; vm_compute; reflexivity. Qed.
Example leaf_only : Cells.check false = true /\ Cells.check true = false.
Proof. vm_compute. split; reflexivity. Qed.
