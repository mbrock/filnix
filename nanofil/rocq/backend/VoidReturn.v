(** A caller reads a long from a function that returns void. The
    [[thunk]] takes the buffer route and the adapter writes a zero word
    with no pointer authority. The caller must see zero rather than void. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Nanofil Require IRNotation.
From Backend Require Import SelectLibraryWitness OpenIR Amd64Word Amd64Machine SelectTerms
  SelectRuntime SelectContext SelectImport SelectIndirectLink Gimso SelectRep.
From Backend Require LinkedIR History Receipt ExitHistory Regs Amd64Compiled Amd64AuditCompiler.
Import ListNotations.
Local Open Scope Z_scope.
Module Test.
Import IRNotation.
Definition f := ir_fn{ "export" "quiet"(L %"x") -> RVoid { @"start": => ret void } }.
Definition wide := ir_fn{ "export" "wide"(L %"a", L %"b", L %"c", L %"d", L %"e", L %"f",
  L %"g", L %"h", L %"i", L %"j", L %"k", L %"l", L %"m", L %"n", L %"o", L %"p", L %"q")
  -> (RClass L) { @"start": => ret %"q" } }.
End Test.
Import Test.
Local Open Scope string_scope.
Definition dst := mkGenv [IFunc f] [] (fun _ _ => None).
Definition s0 := mkCallSite (TAtom "here") (CResult (TAtom "answer") L) (fn_name f)
  [Arg L (Const 7)] [] JRetVoid.
Definition xs := [WInt 7].
Definition inner := mkFunctionCall ".Lquiet..generic" f xs saved_mem child.
Definition many := mkFunctionCall "pizlonatedFIP0_wide" wide (repeat (WInt 7) 17) saved_mem child.
Definition ignore := mkCallSite (TAtom "here") CVoid (fn_name wide) (repeat (Arg L (Const 7)) 17) [] JRetVoid.
(** The second function takes too many arguments for a fast entry.
    It returns the last argument, but this caller ignores the result. *)
Example fixed_buffer : variadic_func wide = false /\ BufferEntry.buffer many = true /\
  BufferEntry.stack_words many = 0 /\ BufferEntry.check wide ignore = true /\
  indirect_call_conv wide CVoid (site_args ignore) (call_arguments many) =
    Some (Converted (repeat (WInt 7) 17) (Some ([],[L]))) /\
  LinkedIR.delivery CVoid (Some ([],[L])) (Ret (WInt 7)) = Some RetVoid.
Proof. vm_compute. repeat split. Qed.
Example entry : BufferEntry.check f s0 = true /\ BufferEntry.buffer inner = true /\
  BufferEntry.stack_words inner = 0 /\
  map BufferEntry.supported [Single;Extended;A;Syntax.F] = [false;false;false;false].
Proof. vm_compute. repeat split. Qed.
Definition E := LinkedIR.E_link (fun _ _ => Some (dst,f)).
Definition zero := Ret (WInt 0).
Definition words := Some ([L],@nil class).
Example miss : Abi.call_signature (site_result s0) (site_args s0) <> Abi.signature (fn_ret f) [L] /\
  returned_env (site_result s0) RetVoid [] = None /\
  LinkedIR.delivery (site_result s0) words RetVoid = Some zero.
Proof. vm_compute. repeat split; discriminate. Qed.

Lemma run (R : effect) : LinkedIR.crossing R dst f s0 xs saved_mem zero saved_mem.
Proof.
  exists xs,words. eexists. exists (-1). eexists. exists RetVoid.
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
  split; [apply rt_step,open_core,step_next; reflexivity|]. repeat split; reflexivity.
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
  exists xs,words,RetVoid. eexists. exists (-1). eexists. exists K',ro,arr.
  split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [lia|]. split; [apply rt_step,open_core,step_next; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact I|]. split; [reflexivity|].
  split; [intros n b Bad; contradiction|]. split; [exact Pc|]. split; [exact Restore|]. split; [exact Parent|].
  split.
  - split; [reflexivity|]. split; [reflexivity|]. exists 0,0,CNone. split; [now split|].
    split; [left; left; split; [constructor|now left]|repeat split].
  - split; [exact Heap|]. split; [exact Lock|]. split; [exact Back|]. split; [exact End|].
    split; [exact Scan|]. split; [destruct Held; constructor; assumption|]. split; [exact accept|apply History.start].
Qed.

Example compiled : validated [IFunc f;IFunc wide] /\ exists code, compiles_to_amd64 [IFunc f;IFunc wide] code.
Proof.
  split; [vm_compute; reflexivity|].
  let x := eval vm_compute in (Amd64Compiled.force_pieces (Regs.module_code_allocated [IFunc f;IFunc wide])) in
  lazymatch x with Some ?os => exists (Amd64AuditCompiler.output_lines os),os end.
  vm_compute. easy.
Qed.
