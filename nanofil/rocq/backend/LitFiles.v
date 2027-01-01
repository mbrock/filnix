(** The caller tries to overwrite the message for error number two. *)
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
  @"entry": %"p":P = Copy $"g"; call %"q":P = $"strerror"(W #2);
    %"dest":A = (Check 0 1 Write 1) %"q"; store Wb [%"dest" + 0] <- #1 => ret void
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
  ImageEnvironment.Row (TAtom "strerror") None [O] (ImageEnvironment.Function 6144);
  ImageEnvironment.Row free_name None [O] (ImageEnvironment.Function 5120);
  ImageEnvironment.Row PublishedData.key None [O] (ImageEnvironment.Data (Cache 16 64) false)].
Definition impl := "fail".
Definition labels (_:nat) := List.concat locals ++ [("pizlonated_g",8204);("filc_free_singleton",2048);("filc_current_marking_state",32);(impl,8193);("pizlonated_inner",8194);(SelectFree.implementation,8201);("pizlonated_free",8202);("message",8211);("pizlonated_strerror",8212)].
Definition T := ImageEnvironment.Table labels objects (fun _ _ n => n) fast (fun _ => false) (fun _ => origins) 2064.
Definition reply u := let x := 112 in let b := bytes u in
  set_reg S64 RAX 0 (set_reg S64 RDX 8 (set_bytes (write_at S64 (write_at S64 b 256 x) 512 x) u)).
Definition slot := Oid 112 O.
Definition live := mkRegion slot 128 GlobalData Live.
Definition mark (z x:Z) := if x =? 96 then z else if x =? 110 then 3 else if x =? 112 then 69 else if x =? 113 then 78 else if x =? 114 then 79 else if x =? 115 then 69 else if x =? 116 then 78 else if x =? 117 then 84 else 0.
Definition give (_:machine) : option machine := None.
Definition take := give.
Definition serve u := if (bytes u 96 =? 128) && (word_at u 256 =? 2) then Some (reply u) else None.
Definition answer (n:string) u := if String.eqb n impl then None else if String.eqb n "message" then serve u else if String.eqb n poll_helper then Some u else
  if String.eqb n "filc_allocate" then give u else if String.eqb n SelectFree.implementation then take u else
  if String.eqb n "pizlonated_g" then if Z.testbit (read_at S8 (bytes u) 62) 1 then None else Some (ImageEnvironment.pair_result 64 u) else
  if String.eqb n "pizlonated_inner" then ImageEnvironment.fake (ImageEnvironment.Row (TAtom "inner") None [O] (ImageEnvironment.Function 4096)) u else
  if String.eqb n "pizlonated_strerror" then ImageEnvironment.fake (ImageEnvironment.Row (TAtom "strerror") None [O] (ImageEnvironment.Function 6144)) u else
  if String.eqb n "pizlonated_free" then ImageEnvironment.fake (ImageEnvironment.Row free_name None [O] (ImageEnvironment.Function 5120)) u else SelectFreeExample.fallback n u.
Definition runtime := ImageEnvironment.Helpers answer (fun n _ => if String.eqb n impl || String.eqb n "message" then Some LibraryAbort else if String.eqb n SelectFree.implementation || String.eqb n "pizlonated_g" || String.eqb n "filc_allocate" then Some Exhausted else None).
Definition fixed_words := Eval vm_compute in [(128,131072);(2048,2064);(2056,7*2^48)] ++
  map (fun row => (snd row+16,1)) (firstn 2 origins) ++
  JointFiles.object_words 4096 0 8193 0 ++ JointFiles.object_words 5120 8201 8203 1065 ++
  JointFiles.object_words 6144 0 8211 0 ++ JointFiles.object_words leafbase 32832 33184 1 ++ flat_map (fun row => [(snd (fst row),snd row)]) origins.
Definition image x := if x <? 96 then bytes PublishedData.state x else if x <? 128 then mark 128 x else fold_right (fun r m => write_at S64 m (fst r) (snd r)) (fun _ => 0) fixed_words x.
Definition s := mkMachine (regs ArenaEntry.s) (fun _ => false) image (fun _ => true).
Definition cell := mkPtr 112 (Ro slot).
Definition initial := mkMem (fun x => if x <? 112 then 0 else mark 128 x) [live;PublishedData.obj] (fun _ => CNone) (fun _ => None).
Definition first := mkFunctionCall (impl_symbol 1 "root") Body.main [] initial s.
Definition patch (_:nat) : list (string * Z) := [].
Definition choose (_:Fin.t 2) x := if x =? 8193 then Some impl else if x =? 8211 then Some "message" else if x =? 8201 then Some SelectFree.implementation else None.
Definition root : Fin.t 2 := Fin.F1.
Definition li : Fin.t 2 := Fin.FS Fin.F1.
Definition providers : list (name * Fin.t 2) := [].
Definition library (_:Fin.t 2) n := if name_eqb n (TAtom "inner") then Some (LibraryMixed.Spec 0 8194 8193 (RClass W) []) else
  if name_eqb n (TAtom "strerror") then Some (LibraryMixed.Spec 0 8212 8211 (RClass P) [W]) else
  if name_eqb n free_name then Some (LibraryMixed.Spec 1065 8202 8201 RVoid [P]) else None.
Definition provide (i:Fin.t 2) n := Fin.eqb i root && name_eqb n PublishedData.key.
Definition below (_:Fin.t 2) := false.
Definition units (_:Fin.t 2) := O.
Definition locate := Ownership.locate 2 points 0.
Definition relocate i := Resolution.resolve T patch (Ownership.number 2 i).
Definition fixed x := 16 <= x < 64 \/ 1024 <= x < 81904.
Definition phase v m := (m_regions m = [live;PublishedData.obj] /\ bytes v 96 = 128) /\
  (forall x, 96 <= x < 128 -> mapped v x = true) /\
  forall x, 96 <= x < 112 -> bytes v x = mark (bytes v 96) x.
Definition agrees v m := forall x, 112 <= x < 128 -> bytes v x = m_bytes m x /\ m_aux m x = CNone /\ atomic_address m x = None.
Definition history v m := phase v m /\ (forall x, fixed x -> bytes v x = image x /\ mapped v x = true) /\ agrees v m.
Definition lower n := if name_eqb n (TAtom "inner") then Some 4096 else if name_eqb n (TAtom "strerror") then Some 6144 else if name_eqb n free_name then Some 5120 else None.
Definition imports n := match lower n with Some _ => true | _ => false end.
Definition valid n v := (n = "pizlonated_g" /\ published v (Cache 16 64)) \/ n = "filc_allocate".
Definition loan c n (_:machine) := n = "filc_allocate" -> DirectGrants.frame first (call_machine c).
Definition world := SelectRuntime.World valid loan history (fun _ _ => released)
  (fun _ => (64,64)) PublishedData.table origins 2064 lower (fun _ => False) (fun _ _ => False) fast imports [PublishedData.key] empty_frame (0,0).
Definition V := @ImageViews.constant 2 world.
Lemma accepted : ImageBuild.check T 0 source lines points 2 = true.
Proof. vm_compute. reflexivity. Qed.
Definition raw := ImageBuild.files T 0 source lines points 2 accepted choose runtime (fun _ _ => None).
Definition rt i := SelectCrossEdge.rt (raw i).
Definition files := NextChoice.image raw (DirectManifest.owner providers) V.
