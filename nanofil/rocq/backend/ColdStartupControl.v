(** The first file copies the address of a table in the second file.
    Its only entry points at a private object there. The loader must
    find the call to the [[getter]] and install that pointer in the IR
    without changing either machine word. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics IRNotation.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64File SelectRuntime SelectTerms
  SelectCrossEdge ImageEnvironment ImageViews.
From Backend Require ColdStartup ColdProvider EntryLoader EntryPacket Frozen HeapCheck ImageBuild JointFiles
  ImageLines LinkedSafety MachineReplay MainFiles Ownership ResolutionControl.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition main := ir_fn{ "export" "main"(W %"argc", P %"argv") -> (RClass W) {
  @"entry": %"p":P = Copy $"table" => ret #0
} }.
Definition table := TAtom "table".
Definition leaf := TAtom "leaf".
Definition source i := if Nat.eqb i 0 then [IFunc main] else
  [IData table (LRo (TAtom "export")) 8 [Sym leaf 0];
   IData leaf (LRo (TAtom "local")) 1 [Zero 8]].
Definition texts := Eval vm_compute in map (fun i => MachineReplay.listing (source i)) [O;1%nat].
Definition lines i := nth i texts [].
Definition place x := 16384 + 32*x.
(** A call can return to a label. Give the line just after each call
    or entry label priority over later lines at the same address. *)
Definition marks i := let ls := lines i in let names := flat_map taken ls in
  let required := false :: map (fun l => ImageLines.anchor l (fun n => existsb (String.eqb n) names)) ls in
  map (fun '(r,needed) => (Z.to_pos (place (Z.pos (fst r))),orb needed (snd r)))
    (combine (ResolutionControl.points lines i) required).
Definition offsets := Eval vm_compute in [marks 0;marks 1].
Definition points i := nth i offsets [].
Definition labels := Eval vm_compute in flat_map (fun i => map (fun r => (fst r,place (snd r)))
  (ResolutionControl.names lines i)) [O;1%nat] ++ [("filc_free_singleton",2048);("filc_current_marking_state",32)].
Definition pos n := match find (fun row => String.eqb (fst row) n) labels with
  | Some row => snd row | None => 0 end.
Definition b := Eval vm_compute in pos "pizlonatedFO_main" + 16.
Definition p := Eval vm_compute in pos (data_object_symbol "table") + 16.
Definition q := Eval vm_compute in pos (data_object_symbol "leaf") + 16.
Definition gp := Eval vm_compute in pos ".LpizlonatedGP_table".
Definition gq := Eval vm_compute in pos ".LpizlonatedGP_leaf".
Definition origins := Eval vm_compute in (None,3200,3264) :: map (fun k =>
  (Some ("main",k),pos (origin_label "main" k),pos (".Lmain..forigin_" ++ k)%string)) ["c";"n"].
Definition fast n := if name_eqb n (fn_name main) then Some (MainFiles.sig,pos MainFiles.entry) else None.
Definition T := Table (fun _ => labels) [Row (fn_name main) (Some O) [] (Function b);
  Row table (Some 1%nat) [O] (Data (Cache gp p) true);Row leaf (Some 1%nat) [] (Data (Cache gq q) true)]
  (fun _ _ n => n) fast (fun _ => false) (fun _ => origins) 2064.
Definition image := LinkedSafety.Build_linked_image T 0 source lines points 2 ResolutionControl.same (fun _ => []) [].
Definition choices := LinkedSafety.Build_routing_choices image (fun _ _ => None) [] (fun _ _ => None)
  (fun _ _ => false) (fun _ => false).
Lemma built : ImageBuild.check T 0 source lines points 2 = true.
Proof. vm_compute. reflexivity. Qed.

(** The saved frame retains the function object and the argument vector.
    The two caches are cold, so neither data object is a caller root. *)
Definition data : list Frozen.object := MainFiles.objects ++
  [(p,p+8,19*2^48+90112,repeat 0 8,[0]);(q,q+8,3*2^48,repeat 0 8,[])].
Definition frames : list Frozen.frame := [(132504,0,3200,3264,[2;0;0],[b;12288])].
Definition gs : list Frozen.global := [(1,"table",gp,p,[0;0]);(1,"leaf",gq,q,[0;0])].
Definition words := Eval vm_compute in JointFiles.object_words b (pos MainFiles.entry) (pos ".Lmain..generic") MainFiles.sig ++
  [(128,131072);(2048,2064);(2056,7*2^48);(256,MainFiles.argc);(264,12288);(272,12288);(520,12288);(528,12288);
   (144,132504);(132512,3200);(132520,b);(132528,12288);(3200,3264);(3280,2)] ++
  flat_map (fun r => [(snd (fst r),snd r);(snd r+16,1)]) (tl origins).
Definition s := Eval vm_compute in Frozen.words (pos (ColdProvider.table_name table)) [0;0;pos (getter_symbol "leaf")]
  (fold_right (fun r => Frozen.words (fst r) [snd r])
    (Frozen.words 12288 [12288;0] (Frozen.storage data [] [])) words).
Definition machine0 := set_reg S64 RSI b MainFiles.initial.
Definition model := World (valid_call MainFiles.model) (borrows MainFiles.model)
  (fun v m => m_regions m = map Frozen.region_of data /\ word_at v (b+8) = pos ".Lmain..generic")
  (lock_state MainFiles.model) (ColdProvider.pair T) (cache_at T O) origins 2064 (lower T)
  (fun _ => False) (fun _ _ => False) fast (foreign_function T) [] empty_frame (2^47,2^48).
Definition V := @Views 2 model (fun _ => valid_call model) (fun _ => borrows model)
  (fun _ => cache_at T O) (fun i => imports T (Ownership.number 2 i)) (fun _ => origins)
  (fun _ _ _ => iff_refl _) (fun _ _ _ _ => iff_refl _).
Definition prepare := ColdStartup.prepare image choices ImageBuild.inert V MainFiles.root data [] s machine0
  ".Lmain..generic" main MainFiles.argc MainFiles.argv built [mkPtr p (Ro (global_id p))] MainFiles.argv
  frames gs 2064 (EntryLoader.descriptors T O) [b] (fun _ => machine0).
Definition c := ColdStartup.first data [] s machine0 ".Lmain..generic" main MainFiles.argc MainFiles.argv [(p,[q])].

Example accepted : prepare = Some [(p,[q])] /\ 0 < q /\
  word_at (call_machine c) p = 0 /\ word_at (call_machine c) 90112 = 0 /\
  read_at S64 (m_bytes (call_memory c)) p = q /\ m_aux (call_memory c) p = Ro (global_id q) /\
  represents_memory (at_file V MainFiles.root) (call_machine c) (call_memory c).
Proof. vm_compute. repeat split; reflexivity. Qed.

(** A retained table would have to agree with the machine immediately.
    Adding it to the retained set must therefore fail the heap test. *)
Example retained : let ks := Frozen.retained data frames gs [] in
  HeapCheck.heap_ok ks (call_memory c) (call_machine c) = true /\
  HeapCheck.heap_ok (global_id p :: fst ks,snd ks) (call_memory c) (call_machine c) = false.
Proof. vm_compute. split; reflexivity. Qed.

(** A writable environment pointer to the table disappears during
    conversion. Only the scan of the original packet detects it. *)
Example environment : let scan := ColdStartup.scan image choices ImageBuild.inert V MainFiles.root
    data [] s built frames gs in
  scan (EntryPacket.converted MainFiles.argc MainFiles.argv) = true /\
  scan (EntryPacket.sent MainFiles.argc MainFiles.argv (global_id p)) = false.
Proof. vm_compute. split; reflexivity. Qed.
