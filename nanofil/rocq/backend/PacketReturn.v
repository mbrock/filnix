(** The processor makes two calls where the source program makes one.
    We follow both return addresses to check that execution resumes
    at the right instruction in the sender. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  SelectStack SelectMap SelectFramedSafety FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime
  PacketPlacement PacketSpace PacketLinks PacketFirst PacketStates PacketFacts PacketScan.
From Backend Require PacketRoot SelectLibrary SelectIndirectLink.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import PacketIR PacketTrace PacketDelivery PacketBodyCut.
From Backend Require SelectGenericSend SelectReturn.
Lemma transferred : step pair locate relocate src p quiet SelectIndirectLink.generic_line u =
    Some (next dst q (Some (into src p u dst q)),call_machine child).
Proof.
  assert (Hit : foreign pair locate relocate src SelectIndirectLink.generic_line u = Some (dst,q)) by (vm_compute; reflexivity).
  unfold step. rewrite Hit. unfold enter_local.
  assert (Ok : (Nat.ltb (S p) (List.length (code (pair src))) && accessible S64 (wrap S64 (get_reg S64 RSP u - 8)) u) = true) by (vm_compute; reflexivity).
  rewrite Ok. reflexivity.
Qed.
Lemma returned : step pair locate relocate dst 118 quiet (Ins "ret" None []) y =
    Some (next src (S p) (Some (back dst src (S p) v)),v).
Proof.
  assert (Hop : hop dst 118 y = Some (src,S p,false)) by (vm_compute; reflexivity).
  destruct (cross _ _ _ _ _ _ Hop) as (op & suf & args & Here & Step).
  change (Some (Ins "ret" None []) = Some (Ins op suf args)) in Here. injection Here as <- <- <-. exact Step.
Qed.
Lemma final_return : exists last, step pair locate relocate src 64 quiet (Ins "ret" None []) z =
    Some (done (Procedure (Returned (SelectReturn.caller_pc (call_machine first)))),last).
Proof.
  assert (H : option_map fst (step pair locate relocate src 64 quiet (Ins "ret" None []) z) =
    Some (done (Procedure (Returned (SelectReturn.caller_pc (call_machine first)))))) by (vm_compute; reflexivity).
  destruct (step _ _ _ _ _ _ _ _) as [[a s]|]; [|discriminate]. exists s. injection H as ->. reflexivity.
Qed.
From Backend Require Import PacketBody.
Theorem pair_return : exists v z last h hcall hret epilogue y body_pc body_state,
  reaches pair locate relocate src first getter_log src p u /\
  nth_error (code A) p = Some SelectIndirectLink.generic_line /\
  step pair locate relocate src p hcall SelectIndirectLink.generic_line u =
    Some (next dst q (Some (into src p u dst q)),call_machine child) /\
  local_steps dst (q,call_machine child) (body_pc,body_state) /\
  body_start B child W E body_pc body_state /\ local_steps dst (body_pc,body_state) (epilogue,y) /\
  nth_error (code B) epilogue = Some (Ins "ret" None []) /\
  step pair locate relocate dst epilogue hret (Ins "ret" None []) y =
    Some (next src (S p) (Some (back dst src (S p) v)),v) /\
  PacketRoot.result E W (env B) child (Returned k) v RetVoid t /\
  PacketRoot.packet_delivery E (fun K => returned_slots W F child v K t) F W (env B) child k v RetVoid t /\
  LinkedIR.accepted E (env A) site xs m RetVoid t /\
  get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = 8 /\ SelectGenericSend.cell_at (call_machine child) v 0 0 0 /\
  local_steps src (S p,v) (last,z) /\
  nth_error (code A) last = Some (Ins "ret" None []) /\
  exists final, step pair locate relocate src last h (Ins "ret" None []) z =
    Some (done (Procedure (Returned (SelectReturn.caller_pc (call_machine first)))),final).
Proof.
  exists v,z,64%nat,quiet,quiet,quiet,118%nat,y,5%nat,body_state.
  split; [exact to_call|]. split; [reflexivity|]. split; [exact transferred|].
  split; [refine (follow_steps 46 dst q start 5 _); vm_compute; reflexivity|].
  split; [exact body_enter|]. split; [refine (follow_steps 42 dst 5 body_state 118 _); vm_compute; reflexivity|].
  split; [reflexivity|]. split; [exact returned|]. split; [exact file_result|]. split; [exact delivered|].
  split; [exact accepted|]. destruct result_regs as (R & Len & Cell).
  split; [exact R|]. split; [exact Len|]. split; [exact Cell|].
  split; [refine (follow_steps 17 src 297 v 64 _); vm_compute; reflexivity|]. split; [reflexivity|exact final_return].
Qed.
