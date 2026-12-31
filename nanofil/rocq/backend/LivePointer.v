(** The caller expects a word, so its signature differs from the void
    signature of free. The adapter gets a live pointer through the
    thread buffer. We check the freed bit and use the returned cell
    to step the IR caller with the same object now empty. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine IRNotation.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
 Amd64ProcedureLoop Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage SelectIndirectLink
 OutsideRow OutsideReplay SelectGenericSend SelectRep Regs OpenIR SelectImport ImageViews.
From Backend Require FastPair ImageBuild MachineReplay ResolutionControl SelectFreeLink LiveFiles FreeBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition send := ir_fn{ "export" "send"(P %"fn", P %"x") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : W = %"q"(P %"x") => ret %"r"
} }.
Definition source (_:nat) := [IFunc send].
Definition lines (_:nat) := ltac:(let l := eval vm_compute in (MachineReplay.listing [IFunc send]) in exact l).
Definition T := I.Table (fun j => (SelectFreeLink.adapter,8193)::(impl_symbol 1065 "free",8201)::ResolutionControl.names lines j)
  [I.Row free_name None [O] (I.Function 4096)] (fun _ _ n => n)
  (fun n => if name_eqb n free_name then Some (1065,8201) else None)
  (fun _ => false) (fun _ => []) 16.
Example built : ImageBuild.check T 0 source lines (ResolutionControl.points lines) 1 = true.
Proof. vm_compute. reflexivity. Qed.
Definition input := set_reg S64 R9 112 (set_reg S64 R8 112 (set_bytes
 (write_at S64 (write_at S64 (write_at S64 (write_at S64 (write_at S64 FastPair.data 96 128) 104 0)
   4096 8201) 4104 8193) 4112 1065) FastPair.input)).
Definition release u :=
  let p := word_at u (tls u + thread_cc_inline_buffer) in
  let lo := word_at u (tls u + thread_cc_inline_aux_buffer) in
  match LiveFiles.take (set_reg S64 RCX lo (set_reg S64 RDX p u)) with
  | None => None
  | Some v => Some (set_reg S64 RDX 8 (set_bytes (write_at S64 (write_at S64 (bytes v)
      (tls v + thread_cc_inline_buffer) 0) (tls v + thread_cc_inline_aux_buffer) 0) v)) end.
Definition files := ImageBuild.files T 0 source lines (ResolutionControl.points lines) 1 built
  (fun _ x => if x =? 8193 then Some SelectFreeLink.adapter else None)
  (I.Helpers (fun n u => if String.eqb n SelectFreeLink.adapter then release u else None) (fun _ _ => None)) (fun _ _ => None).
Definition run n := MachineReplay.replay files (fun _ => None) (fun _ _ => None) n [] i 5 input.
Definition at_step n := match run n with Some (_,_,_,u) => u | _ => input end.
Definition u := at_step 45.
Definition v := at_step 46.
Example freed : checked files T = true /\
  (match run 45 with Some (_,_,p,_) => nth_error (lines O) p = Some generic_line | _ => False end) /\
  get_reg S64 RSI u = 4096 /\ word_at u 4104 = 8193 /\ word_at u 4112 = 1065 /\
  word_at u 96 = 128 /\ word_at u 104 = 0 /\ cell_at u u 0 112 112 /\
  word_at v 96 = 112 /\ word_at v 104 = 2^50 /\ cell_at u v 0 0 0 /\ release v = None /\
  match run 55 with Some (_,_,p,t) => p=76%nat /\ get_reg S64 RDX t = 0 | _ => False end.
Proof. vm_compute. repeat split. Qed.
Definition memory r := mkMem (fun _ => 0) [r] (fun _ => CNone) (fun _ => None).
Definition before := memory LiveFiles.live.
Definition after := memory LiveFiles.dead.
Definition argp := mkPtr 112 (Obj LiveFiles.slot).
Definition ge := env (files i).
Definition site := mkCallSite (TAtom "entry") (CResult (TAtom "r") W) free_name [Arg P (Tmp (TAtom "x"))] [] (JRet (Tmp (TAtom "r"))).
Definition old := [(TAtom "q",WPtr (mkPtr 4096 (Fn free_name)));(TAtom "x",WPtr argp)].
Definition cfg := mkConfig (mkFrame send old [] None (Exec (site_label site)
  [RawCall (site_result site) (Tmp (TAtom "q")) (site_args site)] (site_jump site))) [] before (-1).
Definition child := invoke (Binding SelectFreeLink.adapter (free_signature free_name) ge) [WPtr argp] before u
  (address_of (addr (files i)) 61).
Example ir : open_step E_safe ge cfg (resume_external cfg site ((TAtom "r",WInt 0)::old) after).
Proof.
  apply open_core. refine (free_step E_safe ge cfg site (TAtom "q") 4096 [WPtr argp] (Ret (WInt 0)) after _
    (at_file (view T) i) (SelectFootprint.plain (fun _ => False)) (fun _ => false) child v RetVoid _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  all: try reflexivity; try exact I.
  - exists 0,0,CNone. split; [vm_compute; split; reflexivity|]. split; [apply SelectFlow.null_home; reflexivity|]. now repeat split.
  - exists argp,(Some ([W],[])). now split.
Qed.
