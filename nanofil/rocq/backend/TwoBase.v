(** One instruction reaches two library adapters. The loader registers
    both objects at once, so neither can hide a hit on the other. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64ProcedureLoop Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage SelectIndirectLink
  OutsideRow SelectDriver SelectRep ImageViews Amd64Compiled Regs OutsideReplay.
From Backend Require FastPair ImageBuild ImageEnvironment MachineReplay ResolutionControl SelectImport
  Sites Indirect Inventory Provider NextChoice DirectManifest ImageRows SelectDynamicForm SelectImportLane
  SelectRebind Ownership OpenIR SelectFreeLink Amd64Step.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition base (f:bool) := if f then 4096 else 5120.
Definition sym f := fn_name (targetF f).
Definition entry f := I.Row (sym f) None [O] (I.Function (base f)).
Definition T := I.Table (fun j => (key true,adapter true)::(key false,adapter false)::
  (impl_symbol 135 "close",9487424)::ResolutionControl.names (ls miss) j)
  [entry true;entry false] (fun _ _ n => n)
  (fun n => if name_eqb n (sym true) then Some (135,9487424) else None)
  (fun _ => false) (fun _ => []) 16.
Definition points := ResolutionControl.points (ls miss).
Example built : ImageBuild.check T 0 (src miss) (ls miss) points 1 = true.
Proof. vm_compute. reflexivity. Qed.
Definition choose (_:Fin.t 1) x := if x =? adapter true then Some (key true) else
  if x =? adapter false then Some (key false) else None.
Definition helpers := I.Helpers (fun _ _ => None) (fun _ _ => Some Exhausted).
Definition raw := ImageBuild.files T 0 (src miss) (ls miss) points 1 built choose helpers (fun _ _ => None).
Definition loc x := option_map (fun q => (i,q)) (line_at (addr (raw i)) x).
Definition header u f := let b := base f in
  Amd64Step.accessible S64 b u = true /\ word_at u b = (if f then 9487424 else 0) /\
  Amd64Step.accessible S64 (b+8) u = true /\ word_at u (b+8) = adapter f /\
  Amd64Step.accessible S64 (b+16) u = true /\ word_at u (b+16) = tag f.
Definition W0 := I.view_of T O (World (fun _ _ => False) (fun _ _ _ => True)
  (fun u _ => header u true /\ header u false) (fun _ _ => released) (fun _ => (0,0)) (fun _ => None)
  [] 16 (fun _ => None) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (0,0)).
Definition V := @ImageViews.constant 1 W0.
Definition files := NextChoice.image raw (DirectManifest.owner []) V.
Definition input f := set_reg S64 RCX (base f) (set_reg S64 RDX (base f) (set_bytes
  (write_at S64 (write_at S64 (write_at S64 (write_at S64 (write_at S64 (bytes (initial true))
    5104 5120) 5112 (5120+131*2^48)) 5120 0) 5128 (adapter false)) 5136 0) (initial true))).
Example reaches f : represents_memory (at_file V i) (input f) SelectFreeLink.empty /\
  function_check_res (env (files i)) (mkPtr (base f) (Fn (sym f))) = Some ok /\
  match MachineReplay.replay files loc (fun _ _ => None) 51 [] i 5 (input f) with
  | Some (_,j,p,u) => nth_error (ls miss O) p = Some generic_line /\ get_reg S64 RSI u = base f /\
    represents_memory (at_file V i) u SelectFreeLink.empty /\
    match FunctionImage.step files loc (fun _ _ => None) j p (fun _ => false) generic_line u with
    | Some (done (RuntimeStop name Exhausted),_) => name = key f
    | _ => False end
  | _ => False end.
Proof. destruct f; vm_compute; repeat split. Qed.
Definition test (j:Fin.t 1) os x := Sites.full raw V [] loc (fun _ => false) T j os x &&
  match action x with
  | Instruction _ _ _ op => match SelectDynamicForm.decode op with
    | Some (_,out,_,t,_,_,_,_,_) => (t =? 1598) &&
      match SelectImportLane.binding_of (context x) out with CTuple _ => false | _ => true end
    | _ => false end
  | _ => false end.
Example passes : match force_pieces (module_code_allocated (src miss O)) with
  | Some os => List.length (filter (test i os) (items (src miss O))) = 1%nat
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.
