(** Two files define local functions called writer that return different
    numbers. Each pointer must select its own definition even when the
    inventory lists the second file first. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Layout Amd64Compiled Amd64AuditCompiler ImageEnvironment PrivateOwners.
From Backend Require Regs ImagePrivate ImageBuild ResolutionControl DirectManifest Resolution
  PrivateControl Ownership Inventory ImageViews SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition md i := [IFunc (if Nat.eqb i 0 then PrivateControl.Source.first else PrivateControl.Source.second)].
Definition plan i := ImagePrivate.plan i (md i).
Definition source i := ImagePrivate.qualify (plan i) (md i).
Definition writer i := ImagePrivate.rename (plan i) (TAtom "writer").
Definition listing i := match force_pieces (Regs.module_code_allocated (source i)) with
  | Some os => output_lines os | None => [] end.
(** Two adjacent labels can share an address. The line immediately
    after the entry label must win the lookup at that address. *)
Definition marks i := let xs := ResolutionControl.points listing i in
  let ps := seq 0 (List.length (listing i)) in
  let anchored := flat_map (fun p => match nth_error (listing i) p with
    | Some l => if ImageLines.anchor l (fun n => existsb (String.eqb n) (flat_map Amd64File.taken (listing i))) then [S p] else []
    | _ => [] end) ps in
  map (fun p => let x := ImageLines.offset xs p in (Z.to_pos (16*x),
    match find (fun q => Z.eqb x (ImageLines.offset xs q)) anchored with
    | Some q => Nat.eqb p q | None => snd (nth p xs (1%positive,false)) end)) ps.
Definition offsets := Eval vm_compute in [marks 0;marks 1].
Definition points i := nth i offsets [].
Definition labels i := map (fun p => (fst p,16*snd p)) (ResolutionControl.names listing i).
Definition address i := match find (fun p => String.eqb (fst p) (function_object_symbol (name_text (writer i)))) (labels i) with
  | Some (_,x) => x+16 | None => 0 end.
Definition obj i j := Row (writer i) (Some i) [] (Function (address j)).
Definition image := Table labels [obj 1 1;obj 0 0] (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 16.
Definition owners := @extend 2 image source listing [].
Example checked : ImagePrivate.prepare [md 0;md 1] = Some [plan 0;plan 1] /\
  ImageBuild.check image 0 source listing points 2 = true /\
  Resolution.check image 0 listing points 2 ResolutionControl.same (fun _ => []) (fun _ _ => None) = true.
Proof. vm_compute. repeat split. Qed.
Definition raw := ImageBuild.files image 0 source listing points 2 (proj1 (proj2 checked))
  (fun _ _ => None) ImageBuild.inert (fun _ _ => None).
Definition views := @ImageViews.constant 2 (view_of image 0 SelectRuntime.arena_world).
Definition assigned ps := forallb (fun i => forallb (Inventory.assigned raw views ps i)
  (functions image)) (Ownership.enumerate 2).

(** The same inventory check rejects the empty manifest and accepts
    both private owners. Swapping their addresses defeats both lookups. *)
Example covered : assigned [] = false /\ assigned owners = true.
Proof. vm_compute. split; reflexivity. Qed.
Example distinct : DirectManifest.owner owners (writer 0) = Some Fin.F1 /\
  DirectManifest.owner owners (writer 1) = Some (Fin.FS Fin.F1) /\
  DirectManifest.owner owners (TAtom "writer") = None /\
  @add 2 image source listing (obj 0 1) = [] /\ @add 2 image source listing (obj 1 0) = [].
Proof. vm_compute. repeat split. Qed.
