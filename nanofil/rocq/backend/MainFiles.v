(** The public entry reads two of the three words that libc sends.
    The worker runs in a second file. The library only has a generic
    entry, so the caller must fetch its object and send a packet. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine IRNotation.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64ProcedureLoop Amd64File
  Amd64Poll SelectRuntime SelectTerms SelectCrossEdge ImageEnvironment FunctionImage.
From Backend Require ImageBuild MachineReplay ResolutionControl Resolution Ownership NextChoice DirectManifest
  ImageViews JointWorld JointFiles LibraryMixed PacketManifest DirectEntry Placement Joint.
From Backend Require LinkedSafety Frozen.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition main := ir_fn{ "export" "main"(W %"argc", P %"argv") -> (RClass W) {
  @"entry": call void $"worker"(); call void $"log"() => goto poll "done";
  @"done": => ret #0
} }.
Definition worker := ir_fn{ "export" "worker"() -> RVoid { @"entry": => ret void } }.
Definition source i := [IFunc (if Nat.eqb i 0 then main else worker)].
Definition texts := Eval vm_compute in map (fun i => MachineReplay.listing (source i)) [O;1%nat].
Definition lines i := nth i texts [].
Definition place (x:positive) := Pos.add 16384 (Pos.mul 16 x).
Definition points i := map (fun row => (place (fst row),snd row)) (ResolutionControl.points lines i).
Definition symbols := Eval vm_compute in flat_map (fun i => map (fun r => (fst r,16384+16*snd r))
  (ResolutionControl.names lines i)) [O;1%nat].
Definition pos n := match find (fun row => String.eqb (fst row) n) symbols with
  | Some row => snd row | None => 0 end.
Definition b := Eval vm_compute in pos "pizlonatedFO_main" + 16.
Definition bw := Eval vm_compute in pos "pizlonatedFO_worker" + 16.
Definition sig := Eval vm_compute in match Abi.public_object main with Some (Plan.FastAndGeneric tag _ _ _) => tag | _ => 0 end.
Definition entry := impl_symbol sig "main".
Definition worker_label := impl_symbol 1 "worker".
Definition fast n := if name_eqb n (fn_name main) then Some (sig,pos entry) else
  if name_eqb n (fn_name worker) then Some (1,pos worker_label) else None.
Definition origins := Eval vm_compute in (None,3200,3264) :: flat_map (fun n => map (fun k => (Some (n,k),pos (origin_label n k),
  pos (".L" ++ n ++ "..forigin_" ++ k)%string)) ["c";"n"]) ["main";"worker"].
Definition impl := impl_symbol 0 "log".
Definition labels := symbols ++ [("filc_free_singleton",2048);("filc_current_marking_state",32);(impl,8193);("pizlonated_log",8194)].
Definition T := Table (fun _ => labels) [Row (fn_name main) (Some O) [] (Function b);
  Row (fn_name worker) (Some 1%nat) [O] (Function bw);Row (TAtom "log") None [O] (Function 4096)]
  (fun _ _ n => n) fast (fun _ => false) (fun _ => origins) 2064.
Definition patch i := if Nat.eqb i 0 then [("pizlonatedFI1_worker",pos worker_label)] else [].
Definition choose (_:Fin.t 2) x := if x =? 8193 then Some impl else None.
Definition root : Fin.t 2 := Fin.F1.
Definition other : Fin.t 2 := Fin.FS Fin.F1.
Definition providers := [(fn_name worker,other)].
Definition owner := DirectManifest.owner providers.
Definition locate := Ownership.locate 2 points 0.
Definition relocate i := Resolution.resolve T patch (Ownership.number 2 i).
Definition library (_:Fin.t 2) n := if name_eqb n (TAtom "log") then Some (LibraryMixed.Spec 0 8194 8193 RVoid []) else None.
Definition empty_result v := set_reg S64 RAX 0 (set_reg S64 RDX 8 (set_bytes
  (write_at S64 (write_at S64 (bytes v) (get_reg S64 RDI v+128) 0) (get_reg S64 RDI v+384) 0) v)).
Definition helper n v := if String.eqb n impl then Some (empty_result v)
  else if String.eqb n poll_helper then Some v else
  if String.eqb n "pizlonated_log" && (word_at v 4088 =? 4096+131*2^48) then Some (pair_result 4096 v) else None.
Definition H := Helpers helper (fun _ _ => None).
Definition argv := Oid 12288 O.
Definition ptr := WPtr (mkPtr 12288 (Obj argv)).
Definition argc := 2^32 + 1.
Definition objects : list Frozen.object := [(12288,12304,12416,[],[12288;0])].
Definition payload := Frozen.words 12288 [12288;0] (Frozen.M.empty Z).
Definition mem0 := Frozen.memory objects [] payload.
Definition words := Eval vm_compute in JointFiles.object_words b (pos entry) (pos ".Lmain..generic") sig ++
  JointFiles.object_words bw (pos worker_label) (pos ".Lworker..generic") 1 ++ JointFiles.object_words 4096 0 8193 0 ++
  [(128,131072);(2048,2064);(2056,7*2^48);(256,argc);(264,12288);(272,12288);(520,12288);(528,12288);
   (144,132504);(132512,3200);(132520,b);(132528,12288);(3200,3264);(3280,2);
   (12272,12304);(12280,12416);(12288,12288);(12416,12288)].
Definition data := fold_right (fun r m => write_at S64 m (fst r) (snd r)) (fun _ => 0) words.
Definition image := fold_right (fun r m => match r with
  | (Some (n,_),o,info) => write_at S64 (write_at S32 m (info+16) (if String.eqb n "main" then 1 else 0)) o info
  | _ => m end) data origins.
Definition initial := mkMachine (fun r => match r with RSP => 132424 | RDI => 128 | RSI => b | RDX => 24
  | RBX => 31 | R12 => 32 | R13 => 33 | _ => 0 end) (fun _ => false) image (fun x => x <? 2^47-16).
Definition first := mkFunctionCall ".Lmain..generic" main [WInt 1;ptr] mem0 initial.
Definition fixed x := 32 <= x < 36 \/ 1024 <= x < 12288 \/ 12304 <= x < 12416 \/ 12432 <= x < 98304.
Record history v (m:Memory.mem) : Prop := {
  fixed_bytes : forall x, fixed x -> bytes v x = bytes initial x /\ mapped v x = true;
  region_list : m_regions m = m_regions mem0;
  shadows : forall x, x = 12416 \/ x = 12424 -> read_at S64 (bytes v) x mod 2 = 0 /\ read_at S64 (bytes v) x < 98304
}.
Definition model := SelectRuntime.World (fun n _ => n = poll_helper) (fun _ _ _ => True) history
  (fun _ _ => released) (fun _ => (0,0)) (fun _ => None) origins 2064 (lower T)
  (fun _ => False) (fun _ _ => False) fast (foreign_function T) [] empty_frame (2^47,2^48).
Definition V := @ImageViews.constant 2 (view_of T 0 model).
Definition linked := LinkedSafety.Build_linked_image T 0 source lines points 2 ResolutionControl.same patch [].
Definition choices := LinkedSafety.Build_routing_choices linked choose providers library (fun _ _ => false) (fun _ => false).
Example accepted_image : LinkedSafety.check_image linked choices H V first = true.
Proof. vm_compute. reflexivity. Qed.
