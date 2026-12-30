(** Passing an extra argument forces this call through the buffer.
    The function reads only the low half of the first word. It returns
    that half in a full cell, which the caller reads as a long. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Nanofil Require IRNotation.
From Backend Require Import SelectLibraryWitness OpenIR Amd64Word Amd64Machine SelectTerms
  SelectRuntime SelectContext SelectImport SelectIndirectLink Gimso SelectRep.
From Backend Require LinkedIR History Receipt SelectGenericWords SelectLibrary.
Import ListNotations.
Local Open Scope Z_scope.
Module Test.
Import IRNotation.
Definition f := ir_fn{ "export" "narrow"(W %"x") -> (RClass W) { @"start": => ret %"x" } }.
End Test.
Import Test.
Local Open Scope string_scope.
Definition dst := mkGenv [IFunc f] [] (fun _ _ => None).
Definition s0 := mkCallSite (TAtom "here") (CResult (TAtom "answer") L) (fn_name f)
  [Arg L (Const 4294967296);Arg L (Const 19)] [] JRetVoid.
Definition xs := [WInt 4294967296;WInt 19].
Definition inner := mkFunctionCall ".Lnarrow..generic" f xs saved_mem child.
Definition E := LinkedIR.E_link (fun _ _ => Some (dst,f)).
Definition zero := Ret (WInt 0).
Example width : indirect_call_conv f (site_result s0) (site_args s0) xs = Some (Converted [WInt 0] None) /\
  LinkedIR.delivery (site_result s0) None zero = Some zero /\
  BufferEntry.buffer inner = true /\ BufferEntry.check f s0 = true /\
  SelectGenericWords.convert (fn_params f) (site_args s0) xs = Some [WInt 0] /\
  call_frame f xs <> packet_frame f ([WInt 0],xs) /\
  Abi.call_signature (site_result s0) (site_args s0) <> Abi.signature (fn_ret f) [W].
Proof. vm_compute. repeat split; discriminate. Qed.
Lemma run (R : effect) : LinkedIR.crossing R dst f s0 xs saved_mem zero saved_mem.
Proof.
  exists [WInt 0],None. eexists. exists (-1). eexists. exists zero.
  split; [exact (proj1 width)|].
  split; [reflexivity|]. split; [lia|]. split; [apply rt_step,open_core,step_next; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact (proj1 (proj2 width))].
Qed.
Lemma accept : LinkedIR.accepted E env s0 xs saved_mem zero saved_mem.
Proof.
  split; [exists 1%nat; split; [reflexivity|]; split; [reflexivity|apply run]|].
  intro Fit. destruct (proj2 (LinkedIR.accept_library _ _ _ _ _ _ saved_safe) Fit) as [Bytes _ Bounds Ids Rows].
  constructor; try assumption. exists [WInt 0]. change ([WInt 0] = [WInt 0] /\ (0 <= 0 < 2^64) /\ True /\ True).
  repeat split; lia.
Qed.
Theorem delivered : Receipt.receipt E model env dst F D inner 0 v s0 zero saved_mem.
Proof.
  destruct visit_delivered as (K' & ro & arr & Pc & Restore & Parent & _ & _ & Heap & Lock & Back & End & Scan & Held & _).
  exists [WInt 0],None,zero. eexists. exists (-1). eexists. exists K',ro,arr.
  split; [exact (proj1 width)|]. split; [exact (proj1 (proj2 width))|].
  split; [reflexivity|]. split; [lia|]. split; [apply rt_step,open_core,step_next; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact I|]. split; [reflexivity|].
  split; [intros n b Bad; contradiction|]. split; [exact Pc|]. split; [exact Restore|]. split; [exact Parent|].
  split.
  - split; [reflexivity|]. split; [reflexivity|]. exists 0,0,CNone. split; [now split|].
    split; [left; left; split; [constructor|now left]|repeat split].
  - split; [exact Heap|]. split; [exact Lock|]. split; [exact Back|]. split; [exact End|].
    split; [exact Scan|]. split; [destruct Held; constructor; assumption|]. split; [exact accept|apply History.start].
Qed.

From Backend Require Regs Amd64Compiled Amd64AuditCompiler.
Example compiled : validated [IFunc f] /\ exists code, compiles_to_amd64 [IFunc f] code.
Proof.
  split; [vm_compute; reflexivity|].
  let x := eval vm_compute in (Amd64Compiled.force_pieces (Regs.module_code_allocated [IFunc f])) in
  lazymatch x with Some ?os => exists (Amd64AuditCompiler.output_lines os),os end.
  vm_compute. easy.
Qed.
