(** The mock helper stops at the first outside call. Its key tells us
    which entry the emitted code reached before any library work. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine IRNotation.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64ProcedureLoop Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage SelectIndirectLink.
From Backend Require FastPair ImageBuild ImageEnvironment MachineReplay ResolutionControl SelectImport.
From Backend Require Import OutsideRow SelectDriver SelectRep ImageViews Amd64Compiled Regs.
From Backend Require Sites Provider.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition exactW := ir_fn{ "export" "send"(P %"fn", W %"x") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : W = %"q"(W %"x") => ret %"r"
} }.
Definition pairW := ir_fn{ "export" "send"(P %"fn", W %"x", W %"y") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"fn";
    rawcall %"r" : W = %"q"(W %"x", W %"y") => ret %"r"
} }.
Definition close := ir_fn{ "export" "close"(W %"x") -> (RClass W) { @"entry": => ret %"x" } }.
Definition chmod := ir_fn{ "export" "fchmod"(W %"x", W %"y") -> (RClass W) { @"entry": => ret %"x" } }.
Definition targetF (f:bool) := if f then close else chmod.
Definition key (f:bool) := if f then "pizlonated2ET135" else "pizlonatedFI0___fchmod".
Definition adapter (f:bool) := if f then 5005440 else 9495648.
Definition tag (f:bool) := if f then 135 else 0.
Inductive scenario := exact | collision | miss.
Definition caller g := match g with exact => exactW | collision => FastPair.send | miss => pairW end.
Definition src g (_:nat) := [IFunc (caller g)].
Definition ls g (_:nat) := match g with
  | exact => ltac:(let l := eval vm_compute in (MachineReplay.listing [IFunc exactW]) in exact l)
  | collision => FastPair.a
  | miss => ltac:(let l := eval vm_compute in (MachineReplay.listing [IFunc pairW]) in exact l) end.
Definition table g f := I.Table (fun i => (key f,adapter f)::("fast_close",9487424)::ResolutionControl.names (ls g) i)
  [I.Row (fn_name (targetF f)) None [O] (I.Function 4096)] (fun _ _ n => n)
  (fun n => if f && name_eqb n (fn_name close) then Some (135,9487424) else None)
  (fun _ => false) (fun _ => []) 16.
Definition build g f := ImageBuild.check (table g f) 0 (src g) (ls g) (ResolutionControl.points (ls g)) 1.
Definition initial (f:bool) := set_reg S64 R9 3 (set_reg S64 R8 7 (set_bytes
  (write_at S64 (write_at S64 (write_at S64 FastPair.data 4096 (if f then 9487424 else 0))
    4104 (adapter f)) 4112 (tag f)) FastPair.input)).
Definition i := @Fin.F1 0.
Definition fs g f (ok : build g f = true) := ImageBuild.files (table g f) 0 (src g) (ls g)
  (ResolutionControl.points (ls g)) 1 ok (fun _ x => if x =? adapter f then Some (key f) else
    if f && (x =? 9487424) then Some "fast_close" else None)
  (I.Helpers (fun _ _ => None) (fun _ _ => Some Exhausted)) (fun _ _ => None).
Definition trace g f (ok : build g f = true) n :=
  MachineReplay.replay (fs g f ok) (fun _ => None) (fun _ _ => None) n [] i 5 (initial f).
Example G : build miss false = true. Proof. vm_compute; reflexivity. Qed.
Example Frow : build miss true = true. Proof. vm_compute; reflexivity. Qed.
Example Erow : build exact true = true. Proof. vm_compute; reflexivity. Qed.
Example Crow : build collision true = true. Proof. vm_compute; reflexivity. Qed.
Definition view t := @ImageViews.constant 1 (I.view_of t O
  (World (fun _ _ => False) (fun _ _ _ => True) (fun _ _ => True) (fun _ _ => released)
  (fun _ => (0,0)) (fun _ => None) [] 16 (fun _ => None) (fun _ => False) (fun _ _ => False) (fun _ => None) (fun _ => false) [] empty_frame (0,0))).
Definition gate g f := match fn_blocks (caller g) with
  | [b] => match b_insts b with
    | [_;RawCall d _ args] => misses (at_file (view (table g f)) i) (table g f) d args
    | _ => false end
  | _ => false end.
Definition checked (files : Fin.t 1 -> file) t :=
  let md := program (files i) in
  let locate := fun x => option_map (fun q => (i,q)) (line_at (addr (files i)) x) in
  match force_pieces (module_code_allocated md) with
  | Some os => existsb (Sites.full files (view t) [] locate (fun _ => false) t i os) (items md)
  | None => false end.
Definition check g f valid := checked (fs g f valid) (table g f).
Definition verdict g f := match fn_blocks (caller g) with
  | [b] => match b_insts b with
    | [_;RawCall d _ args] => match Abi.call_signature d args with
      | Some sig => if gate g f then "accepted" else
          if (sig =? tag f) && f then "outside-fast-hit" else "other"
      | None => "signature" end
    | _ => "instruction" end
  | _ => "block" end.
Definition dispatch g f valid fuel line service :=
  label_pc (ls g O) (impl_symbol (match g with miss => 18622 | _ => 2529 end) "send") = Some 5%nat /\
  function_check_res (env (fs g f valid i)) (mkPtr 4096 (Fn (fn_name (targetF f)))) = Some ok /\
  match trace g f valid fuel with
  | Some (_,j,p,u) => get_reg S64 RSI u = 4096 /\ nth_error (ls g O) p = Some line /\
    match FunctionImage.step (fs g f valid) (fun _ => None) (fun _ _ => None) j p (fun _ => false) line u with
    | Some (done (RuntimeStop name Exhausted),_) => name = service
    | _ => False end
  | _ => False end.
Example fast_hit : check exact true Erow = false /\
  verdict exact true = "outside-fast-hit" /\
  dispatch exact true Erow 39 SelectImport.fast_line "fast_close".
Proof. vm_compute. repeat split. Qed.
Example width_collision : check collision true Crow = false /\
  verdict collision true = "outside-fast-hit" /\
  dispatch collision true Crow 39 SelectImport.fast_line "fast_close".
Proof. vm_compute. repeat split. Qed.
Example generic_only : check miss false G = true /\ verdict miss false = "accepted" /\
  dispatch miss false G 51 generic_line "pizlonatedFI0___fchmod".
Proof. vm_compute. repeat split. Qed.
Example generic_mismatch : check miss true Frow = true /\ verdict miss true = "accepted" /\
  dispatch miss true Frow 51 generic_line "pizlonated2ET135".
Proof. vm_compute. repeat split. Qed.

(** Neither the loader's choice of keys nor its helpers can hide the
    matching tag at offset sixteen. *)
Example supplier_independent : word_at (initial true) 4112 = 135 /\
  forall choose helpers, checked (ImageBuild.files (table exact true) 0 (src exact) (ls exact)
    (ResolutionControl.points (ls exact)) 1 Erow choose helpers (fun _ _ => None)) (table exact true) = false.
Proof. split; [|intros]. all: vm_compute; reflexivity. Qed.

Example deallocators : forall w, OutsideRow.lookup w zgc_free_name = None /\
  OutsideRow.lookup w free_name = Some (free_signature free_name).
Proof. intro w. split; reflexivity. Qed.
