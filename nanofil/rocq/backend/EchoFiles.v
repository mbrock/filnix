(** The root copies an exported function address, calls a library through
    its local thunk and calls free(NULL). This runtime has no allocator
    and admits only heaps with no regions. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler Amd64Poll Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require ResolutionControl ImageEnvironment ImageLines ImageBuild DirectManifest Resolution Placement Ownership DirectEntry LibraryMixed PacketManifest NextChoice DirectGrants SelectFree SelectFreeExample JointFiles Joint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module Body.
From Nanofil Require Import IRNotation.
Definition main := ir_fn{ "export" "root"() -> RVoid {
  @"entry": %"p":P = Copy $"leaf"; call %"r" : W = $"inner"(W #0);
    call void $"free"(P #0) => ret void
} }.
Definition leaf := JointFiles.Body.leaf.
End Body.
Definition fn_at i := if Nat.eqb i 0 then Body.main else Body.leaf.
Definition source i := [IFunc (fn_at i)].
Definition text i := match force_pieces (module_code_allocated (source i)) with Some out => output_lines out | None => [] end.
Definition two {X:Type} (f:nat -> X) := [f O;f 1%nat].
Definition listings := Eval vm_compute in two text.
Definition lines i := nth i listings [].
Definition position x := 16384 + (x-1)*16.
Definition offsets := Eval vm_compute in two (fun i => map (fun p => (Z.to_pos (position (Z.pos (fst p))),snd p)) (ResolutionControl.points lines i)).
Definition points i := nth i offsets [].
Definition locals := Eval vm_compute in two (fun i => map (fun r => (fst r,position (snd r))) (ResolutionControl.names lines i)).
Definition at_label i n := match find (fun r => String.eqb n (fst r)) (nth i locals []) with Some r => snd r | None => 0 end.
Definition origins := Eval vm_compute in flat_map (fun i => let n := name_text (fn_name (fn_at i)) in
  map (fun k => (Some (n,k),at_label i (origin_label n k),at_label i (".L" ++ n ++ "..forigin_" ++ k)%string)) ["c";"n"]) (seq 0 2).
Definition leafbase := Eval vm_compute in at_label 1 (function_object_symbol "leaf") + 16.
Definition fast n :=
  if name_eqb n free_name then Some (1065,8201) else None.
Definition objects := [ImageEnvironment.Row (TAtom "inner") None [O] (ImageEnvironment.Function 4096);
  ImageEnvironment.Row free_name None [O] (ImageEnvironment.Function 5120);
  ImageEnvironment.Row (TAtom "leaf") (Some 1%nat) [O] (ImageEnvironment.Function leafbase)].
Definition impl := "echo".
Definition labels (_:nat) := List.concat locals ++ [("filc_free_singleton",2048);("filc_current_marking_state",32);(impl,8193);("pizlonated_inner",8194);(SelectFree.implementation,8201);("pizlonated_free",8202)].
Definition T := ImageEnvironment.Table labels objects (fun _ _ n => n) fast (fun _ => false) (fun _ => origins) 2064.
Definition echo count u := set_reg S64 RDX count (set_reg S64 RAX 0 u).
Section Reply.
Variable count : option Z.
Definition enough := match count with Some n => 8 <= n < 2^64 | None => True end.
Definition answer (n:string) u := if String.eqb n impl then option_map (fun z => echo z u) count else if String.eqb n poll_helper then Some u else
  if String.eqb n "pizlonated_inner" then ImageEnvironment.fake (ImageEnvironment.Row (TAtom "inner") None [O] (ImageEnvironment.Function 4096)) u else
  if String.eqb n "pizlonated_free" then ImageEnvironment.fake (ImageEnvironment.Row free_name None [O] (ImageEnvironment.Function 5120)) u else SelectFreeExample.fallback n u.
Definition runtime := ImageEnvironment.Helpers answer (fun n _ =>
  if String.eqb n SelectFree.implementation then Some Exhausted else
  if String.eqb n impl then match count with None => Some LibraryAbort | _ => None end else None).
Definition fixed_words := Eval vm_compute in [(128,131072);(2048,2064);(2056,7*2^48);(17872,1);(18080,1)] ++
  JointFiles.object_words 4096 0 8193 0 ++ JointFiles.object_words 5120 8201 8203 1065 ++
  JointFiles.object_words leafbase 32832 33184 1 ++ flat_map (fun row => [(snd (fst row),snd row)]) origins.
Definition image := fold_right (fun r m => write_at S64 m (fst r) (snd r)) (fun _ => 0) fixed_words.
Definition s := mkMachine (regs ArenaEntry.s) (fun _ => false) image (fun _ => true).
Definition first := mkFunctionCall (impl_symbol 1 "root") Body.main [] ArenaEntry.m s.
Definition patch (_:nat) : list (string * Z) := [].
Definition choose (_:Fin.t 2) x := if x =? 8193 then Some impl else if x =? 8201 then Some SelectFree.implementation else None.
Definition root : Fin.t 2 := Fin.F1.
Definition li : Fin.t 2 := Fin.FS Fin.F1.
Definition providers : list (name * Fin.t 2) := [].
Definition library (_:Fin.t 2) n := if name_eqb n (TAtom "inner") then Some (LibraryMixed.Spec 0 8194 8193 (RClass W) [W]) else
  if name_eqb n free_name then Some (LibraryMixed.Spec 1065 8202 8201 RVoid [P]) else None.
Definition provide (i:Fin.t 2) n := Fin.eqb i root && name_eqb n (TAtom "leaf").
Definition below (_:Fin.t 2) := false.
Definition units (_:Fin.t 2) := O.
Definition locate := Ownership.locate 2 points 0.
Definition relocate i := Resolution.resolve T patch (Ownership.number 2 i).
Definition fixed x := 32 <= x < 36 \/ 1024 <= x < 81904.
Definition history v m := m_regions m = [] /\ forall x, fixed x -> bytes v x = image x /\ mapped v x = true.
Definition lower n := if name_eqb n (TAtom "inner") then Some 4096 else if name_eqb n free_name then Some 5120 else if name_eqb n (TAtom "leaf") then Some leafbase else None.
Definition imports n := match lower n with Some _ => true | _ => false end.
Definition world := SelectRuntime.World (fun _ _ => False) (fun _ _ _ => True) history (fun _ _ => released)
  (fun _ => (0,0)) (fun _ => None) origins 2064 lower (fun _ => False) (fun _ _ => False) fast imports [] empty_frame (0,0).
Definition V := @ImageViews.constant 2 world.
Lemma accepted : ImageBuild.check T 0 source lines points 2 = true.
Proof. vm_compute. reflexivity. Qed.
Definition raw := ImageBuild.files T 0 source lines points 2 accepted choose runtime (fun _ _ => None).
Definition rt i := SelectCrossEdge.rt (raw i).
Definition files := NextChoice.image raw (DirectManifest.owner providers) V.
End Reply.
