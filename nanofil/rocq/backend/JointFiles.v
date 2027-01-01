(** Four compiled files exercise the premises of the proposed image theorem.
    The root reads a cold global, calls a registered helper, passes two
    words to a variadic function and calls a worker that owns a local.
    The worker calls the fourth file before releasing that local. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64ProcedureLoop Amd64File Amd64Compiled Amd64AuditCompiler Amd64Poll Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require ResolutionControl ImageEnvironment ImageLines ImageBuild DirectManifest Resolution Placement Ownership DirectEntry DirectInventory LibraryMixed PacketManifest NextChoice DirectGrants.
From Backend Require LockHeap ViewCold Amd64GetterCold.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module Body.
From Nanofil Require Import IRNotation.
Definition main := ir_fn{ "export" "root"() -> RVoid {
  @"entry": %"p":P = Copy $"g"; %"a":A = (Check 0 8 Read 8) %"p";
    %"value":L = (RawLoad LdL 0) %"a"; call %"r" : W = $"inner"(W #0);
    call void $"v"(W %"r",L %"value"); call void $"w"() => ret void
} }.
Definition varg := ir_fn{ "export" "v"() -> RVoid {
  @"entry": %"cursor" : P = VaArgs #0 => ret void
} }.
Definition worker := ir_fn{ "export" "w"() -> RVoid {
  @"entry": alloca "cell" 8; call void $"leaf"() => ret void
} }.
Definition leaf := ir_fn{ "export" "leaf"() -> RVoid { @"entry": => ret void } }.
End Body.
Definition fn_at i := nth i [Body.main;Body.varg;Body.worker;Body.leaf] Body.main.
Definition source i := [IFunc (fn_at i)] ++ if Nat.eqb i 0 then [IData PublishedData.key LLocal 16 [Zero 16]] else [].
Definition text i := match force_pieces (module_code_allocated (source i)) with Some out => output_lines out | None => [] end.
Definition four {X:Type} (f:nat -> X) := [f O;f 1%nat;f 2%nat;f 3%nat].
Definition listings := Eval vm_compute in four text.
Definition lines i := nth i listings [].
Definition unplaced := Eval vm_compute in ResolutionControl.names lines 0.
Definition position x := match find (fun r => Z.eqb (snd r) x) unplaced with
  | Some ("pizlonatedDO_g",_) => 48 | Some (".LpizlonatedGP_g",_) => 16 | _ => 16384 + (x-1)*16 end.
Definition marks i := let xs := ResolutionControl.points lines i in
  let anchored := flat_map (fun p => match nth_error (lines i) p with Some l => if ImageLines.anchor l (fun n => existsb (String.eqb n) (flat_map taken (lines i))) then [S p] else [] | _ => [] end) (seq 0 (List.length (lines i))) in
  map (fun p => let x := ImageLines.offset xs p in (Z.to_pos (position x), match find (fun q => Z.eqb x (ImageLines.offset xs q)) anchored with Some q => Nat.eqb p q | None => snd (nth p xs (1%positive,false)) end)) (seq 0 (List.length (lines i))).
Definition offsets := Eval vm_compute in four marks.
Definition points i := nth i offsets [].
Definition locals := Eval vm_compute in four (fun i => map (fun r => (fst r,position (snd r))) (ResolutionControl.names lines i)).
Definition local_names i := nth i locals [].
Definition at_label i n := match find (fun r => String.eqb n (fst r)) (local_names i) with Some r => snd r | None => 0 end.
Definition origins := Eval vm_compute in flat_map (fun i => let n := name_text (fn_name (fn_at i)) in
  map (fun k => (Some (n,k),at_label i (origin_label n k),at_label i (".L" ++ n ++ "..forigin_" ++ k)%string)) ["c";"n"]) (seq 0 4).
Definition fast n := if name_eqb n (TAtom "inner") then Some (135,8193) else
  if name_eqb n (TAtom "w") then Some (1,49216) else if name_eqb n (TAtom "leaf") then Some (1,65600) else None.
Definition objects := [ImageEnvironment.Row PublishedData.key (Some O) [] (ImageEnvironment.Data (Cache 16 64) false);
  ImageEnvironment.Row (TAtom "inner") None [O] (ImageEnvironment.Function 4096);
  ImageEnvironment.Row (TAtom "v") (Some 1%nat) [O] (ImageEnvironment.Function 33968);
  ImageEnvironment.Row (TAtom "w") (Some 2%nat) [O] (ImageEnvironment.Function 50352);
  ImageEnvironment.Row (TAtom "leaf") (Some 3%nat) [2%nat] (ImageEnvironment.Function 66320)].
Definition impl := impl_symbol 135 "inner".
Definition labels (_:nat) := List.concat locals ++ [("filc_free_singleton",2048);("filc_current_marking_state",32);(impl,8193);("pizlonated_inner",8194)].
Definition T := ImageEnvironment.Table labels objects (fun _ _ n => n) fast (fun _ => false) (fun _ => origins) 2064.
Definition nine u := set_reg S64 RAX 0 (set_reg S64 RDX 9 u).
Definition answer (n:string) u := if String.eqb n impl then Some (nine u) else if String.eqb n poll_helper then Some u else
  if String.eqb n "pizlonated_inner" && (word_at u 4088 =? 4096+131*2^48) then Some (ImageEnvironment.pair_result 4096 u) else None.
Definition promote_name := "filc_promote_args_to_heap".
Definition can_copy v := (reg64_at v RDI =? 128) && (reg64_at v RSI =? 16) && (98304 <=? stack v) &&
  (word_at v 512 =? 0) && (word_at v 520 =? 0) && (bytes v 81918 =? 0).
Definition stamp := write_at S64 (write_at S64 (fun _ => 0) 81904 81936) 81912 (2*2^48).
Definition copy v := set_reg S64 RAX 81920 (set_reg S64 RDX 81920
  (set_bytes (fun x => if (81904 <=? x) && (x <? 81920) then stamp x else
    write_at S64 (write_at S64 (bytes v) 81920 (word_at v 256)) 81928 (word_at v 264) x) v)).
(** The two runs differ only in whether the promotion helper can allocate
    a snapshot. Both use the same code, initial bytes and contracts. *)
Definition helpers (available : bool) n v := if String.eqb n promote_name then
    (if available && can_copy v then Some (copy v) else None)
  else if String.eqb n Amd64GetterCold.begin_name then
    if ViewCold.allowed v then Some (ViewCold.start v) else None
  else if String.eqb n Amd64GetterCold.end_name && (reg64_at v RDI =? 128)
       then Some (ViewCold.finish v) else answer n v.
Definition stop n (_:machine) := if String.eqb n Amd64GetterCold.begin_name || String.eqb n "filc_promote_args_to_heap" then Some Exhausted else None.
Definition runtime available := ImageEnvironment.Helpers (helpers available) stop.
Definition object_words b entry generic tag := [(b-16,b);(b-8,b+131*2^48);(b,entry);(b+8,generic);(b+16,tag)].
Definition fixed_words := Eval vm_compute in [(128,131072);(2048,2064);(2056,7*2^48);(34048,32832)] ++
  object_words 4096 8193 8195 135 ++ object_words 33968 0 33328 0 ++
  object_words 50352 49216 49984 1 ++ object_words 66320 65600 65952 1 ++
  flat_map (fun row => [(snd (fst row),snd row)]) origins ++
  [(18304,1);(18512,1);(34144,2);(34352,2);(50512,1);(50720,1);(50536,1);(50744,1)].
Definition image := fold_right (fun r m => write_at S64 m (fst r) (snd r)) (fun x => if x <? 80 then bytes ArenaEntry.s x else 0) fixed_words.
Definition s := mkMachine (regs ArenaEntry.s) (fun _ => false) image (fun x => x <? 2^47-16).
Definition first := mkFunctionCall (impl_symbol 1 "root") Body.main [] PublishedData.memory s.
Definition patch i := match i with O => [("pizlonatedFI135_inner",8193);("pizlonatedFI1_w",49216)]
  | 2%nat => [("pizlonatedFI1_leaf",65600)] | _ => [] end.
Definition choose (_:Fin.t 4) x := if x =? 8193 then Some impl else None.
Definition root : Fin.t 4 := Fin.F1.
Definition vi : Fin.t 4 := Fin.FS Fin.F1.
Definition wi : Fin.t 4 := Fin.FS (Fin.FS Fin.F1).
Definition li : Fin.t 4 := Fin.FS (Fin.FS (Fin.FS Fin.F1)).
Definition providers := [(TAtom "v",vi);(TAtom "w",wi);(TAtom "leaf",li)].
Definition library (_:Fin.t 4) n := if name_eqb n (TAtom "inner") then Some (LibraryMixed.Spec 135 8194 8193 (RClass W) [W]) else None.
Definition provide (_:Fin.t 4) (_:name) := false.
Definition below (i:Fin.t 4) := Fin.eqb i li.
Definition units (_:Fin.t 4) := O.
Definition locate := Ownership.locate 4 points 0.
Definition relocate i := Resolution.resolve T patch (Ownership.number 4 i).
Lemma accepted : ImageBuild.check T 0 source lines points 4 = true.
Proof. vm_compute. reflexivity. Qed.
Definition raw available := ImageBuild.files T 0 source lines points 4 accepted choose (runtime available) (fun _ _ => None).
Definition rt available i := SelectCrossEdge.rt (raw available i).
Definition lower n := if name_eqb n (TAtom "inner") then Some 4096 else if name_eqb n (TAtom "v") then Some 33968 else
  if name_eqb n (TAtom "w") then Some 50352 else if name_eqb n (TAtom "leaf") then Some 66320 else None.
Definition imports n := match lower n with Some _ => true | _ => false end.
Definition world history permission borrowing := SelectRuntime.World permission borrowing history LockHeap.generation
  (fun _ => (64,64)) PublishedData.table origins 2064 lower (fun _ => False) (fun _ _ => False) fast imports [] empty_frame (2^47,2^48).
Definition V history permission borrowing := @ImageViews.constant 4 (world history permission borrowing).
Definition files history permission borrowing available := NextChoice.image (raw available) (DirectManifest.owner providers) (V history permission borrowing).
