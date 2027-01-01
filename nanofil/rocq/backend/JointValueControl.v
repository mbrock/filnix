(** This variant of [JointFiles] copies the leaf's address in a variadic
    function without calling the leaf. The loader supplies the leaf's [[getter]],
    but the packet entry rule would require a live data object instead. *)
From Stdlib Require Import List String Bool ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64File Amd64Compiled
  Amd64AuditCompiler Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews
  SelectDriver JointFiles.
From Backend Require Joint JointWorld ResolutionControl Resolution Placement ImageBuild ImageEnvironment
  ImageLines PacketManifest DirectEntry Ownership PacketRoot DirectFrame SelectScope ImageLocalBindings
  DirectManifest NextChoice SelectReturn LockHeap.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module CopyLeaf.
From Nanofil Require Import IRNotation.
Definition varg := ir_fn{ "export" "v"() -> RVoid {
  @"entry": %"cursor" : P = VaArgs #0; %"fn" : P = Copy $"leaf" => ret void
} }.
End CopyLeaf.
Definition source i := if Nat.eqb i 1 then [IFunc CopyLeaf.varg] else JointFiles.source i.
Definition extra := Eval vm_compute in match force_pieces (module_code_allocated (source 1)) with
  | Some out => output_lines out | None => [] end.
Definition lines i := if Nat.eqb i 1 then extra else JointFiles.lines i.

(** The extra getter moves the adapter and its read-only data. Recompute
    the line map and patch the new call to the getter in the fourth file. *)
Definition unplaced := Eval vm_compute in ResolutionControl.names lines 0.
Definition position x := match find (fun r => Z.eqb (snd r) x) unplaced with
  | Some ("pizlonatedDO_g",_) => 48 | Some (".LpizlonatedGP_g",_) => 16 | _ => 16384 + (x-1)*16 end.
Definition marks i := let xs := ResolutionControl.points lines i in
  let anchored := flat_map (fun p => match nth_error (lines i) p with
    | Some l => if ImageLines.anchor l (fun n => existsb (String.eqb n) (flat_map taken (lines i))) then [S p] else []
    | _ => [] end) (seq 0 (List.length (lines i))) in
  map (fun p => let x := ImageLines.offset xs p in (Z.to_pos (position x),
    match find (fun q => Z.eqb x (ImageLines.offset xs q)) anchored with
    | Some q => Nat.eqb p q | None => snd (nth p xs (1%positive,false)) end)) (seq 0 (List.length (lines i))).
Definition offsets := Eval vm_compute in four marks.
Definition points i := nth i offsets [].
Definition locals := Eval vm_compute in four (fun i => map (fun r => (fst r,position (snd r))) (ResolutionControl.names lines i)).
Definition at_label i n := match find (fun r => String.eqb n (fst r)) (nth i locals []) with Some r => snd r | None => 0 end.
Definition origins := Eval vm_compute in flat_map (fun i => let n := name_text (fn_name (fn_at i)) in
  map (fun k => (Some (n,k),at_label i (origin_label n k),at_label i (".L" ++ n ++ "..forigin_" ++ k)%string)) ["c";"n"]) (seq 0 4).
Definition leaf := TAtom "leaf".
Definition objects := firstn 2 JointFiles.objects ++
  [ImageEnvironment.Row (TAtom "v") (Some 1%nat) [O] (ImageEnvironment.Function 34288);
   ImageEnvironment.Row (TAtom "w") (Some 2%nat) [O] (ImageEnvironment.Function 50352);
   ImageEnvironment.Row leaf (Some 3%nat) [1%nat;2%nat] (ImageEnvironment.Function 66320)].
Definition labels (_:nat) := List.concat locals ++ [("filc_free_singleton",2048);("filc_current_marking_state",32);(impl,8193);("pizlonated_inner",8194)].
Definition T := ImageEnvironment.Table labels objects (fun _ _ n => n) fast (fun _ => false) (fun _ => origins) 2064.
Definition patch i := if Nat.eqb i 1 then [("pizlonated_leaf",at_label 3 "pizlonated_leaf")] else JointFiles.patch i.
Definition provide (i:Fin.t 4) n := Fin.eqb i vi && name_eqb n leaf.
Definition locate := Ownership.locate 4 points 0.
Definition relocate i := Resolution.resolve T patch (Ownership.number 4 i).
Lemma accepted : ImageBuild.check T 0 source lines points 4 = true.
Proof. vm_compute. reflexivity. Qed.
Definition raw := ImageBuild.files T 0 source lines points 4 accepted choose (runtime true) (fun _ _ => None).
Definition lower n := if name_eqb n (TAtom "v") then Some 34288 else JointFiles.lower n.
Definition view := @ImageViews.constant 4 (SelectRuntime.World JointWorld.permission JointWorld.borrowing JointWorld.history
  LockHeap.generation (fun _ => (64,64)) PublishedData.table origins 2064 lower (fun _ => False) (fun _ _ => False) fast imports [] empty_frame (2^47,2^48)).
Definition image := NextChoice.image raw (DirectManifest.owner providers) view.
Definition fixed_words := Eval vm_compute in [(128,131072);(2048,2064);(2056,7*2^48);(34368,32832)] ++
  object_words 4096 8193 8195 135 ++ object_words 34288 0 33648 0 ++
  object_words 50352 49216 49984 1 ++ object_words 66320 65600 65952 1 ++
  flat_map (fun row => [(snd (fst row),snd row)]) origins ++
  [(18304,1);(18512,1);(34464,2);(34672,2);(50512,1);(50720,1);(50536,1);(50744,1)].
Definition initial := fold_right (fun r m => Amd64Memory.write_at S64 m (fst r) (snd r))
  (fun x => if x <? 80 then bytes ArenaEntry.s x else 0) fixed_words.
Definition first := mkFunctionCall (impl_symbol 1 "root") Body.main [] PublishedData.memory
  (mkMachine (regs ArenaEntry.s) (fun _ => false) initial (fun x => x <? 2^47-16)).

(** Keep the old file test here so that a refusal in an unrelated
    check cannot make the regression pass. *)
Definition previous i := let A := image i in let md := program A in
  negb (below i && Joint.has raw view providers i) &&
  match force_pieces (module_code_allocated md) with
  | Some os => (DirectFrame.flat md (fun _ => true) ||
      (SelectScope.closed_calls md (fun _ => true) && ImageLocalBindings.checked md (code A) (fun _ => true))) &&
      all_in_family (Joint.selected raw units view providers locate relocate library provide below i os) md
  | None => false end.
Example refused :
  Resolution.check T 0 lines points 4 ResolutionControl.same patch choose = true /\
  Placement.check T 0 source lines points 4 ResolutionControl.same (Resolution.resolve T patch) [] = true /\
  PacketManifest.providers_ok raw units view providers locate relocate = true /\
  forallb (fun i => DirectEntry.check view first i (program (image i))) (Ownership.enumerate 4) = true /\
  locate (SelectReturn.caller_pc (call_machine first)) = None /\
  forallb previous (Ownership.enumerate 4) = true /\
  Joint.packet_values (at_file view vi) (source 1) = false /\
  Joint.JointChecked raw units view providers locate relocate library provide below = false.
Proof. do 7 (split; [vm_compute; reflexivity|]); vm_compute; reflexivity. Qed.

Lemma impossible D c : ~ PacketRoot.Generic.ready (active_world view vi D) (source 1) c.
Proof.
  assert (Copy : value_only_import (source 1) leaf).
  { split; [|repeat split]. exists CopyLeaf.varg,(hd (mkBlock (TAtom "entry") [] [] JRetVoid)
      (fn_blocks CopyLeaf.varg)),(TAtom "fn"). repeat split; cbn; tauto. }
  intro Ready. destruct (PacketRoot.Generic.initial_imported_value _ _ _ Ready _ Copy) as (g & flag & o & Row & _).
  discriminate.
Qed.
Print Assumptions accepted.
Print Assumptions refused.
Print Assumptions impossible.
