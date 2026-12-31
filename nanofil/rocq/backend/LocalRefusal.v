(** The local rule refuses a callee with a stack object. We also check
    what happens in another file when we register a variadic function
    without giving it a public owner. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Memory Semantics IRNotation.
From Backend Require Import Asm Layout Regs Amd64File Amd64Flow Amd64Procedure Amd64Compiled
  SelectTerms SelectCrossEdge SelectDriver SelectFamilies PacketFixture PacketImage PacketHeap.
From Backend Require LocalTable LocalImage LocalRule SameFileVariadic FastPair Sites ImageViews
  SelectInvoke ImageEnvironment SharedLayout ImageLines FunctionImage.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition with_cell := ir_fn{ "export" "leaf"(P %"a", P %"b", P %"c", P %"d") -> RVoid {
  @"entry": alloca "cell" 8; %"cursor" : P = VaArgs #32 => ret void
} }.
Definition md := [IFunc with_cell; IFunc sender].
Definition lines := Eval vm_compute in emitted md.
Definition rows := Eval vm_compute in SharedLayout.sample_rows (loc 32768) lines O None.
Definition addresses := slots rows lines ltac:(vm_compute; reflexivity) (fun _ => None) ltac:(discriminate).
Definition single (_ : Fin.t 1) := File md lines _ addresses (mkGenv md [] free_res) (fun _ => None).
Definition symbols (_ : Fin.t 1) := symbol_address (rt (single LocalTable.root)).

(** Both calls have a local thunk and getter. Only the second callee
    needs storage for a local object. *)
Example refuses_cell : SelectInvoke.no_local_objects leaf = true /\
  SelectInvoke.no_local_objects with_cell = false /\ variadic_func with_cell = true /\
  match force_pieces (module_code_allocated md), List.filter (fam_variadic md) (items md) with
  | Some os,[x] => SameFileVariadic.selected single LocalTable.units symbols LocalTable.V LocalTable.root x = true /\
      LocalRule.arm single LocalTable.units symbols LocalTable.V [] LocalTable.root os x = false
  | _,_ => False end.
Proof. vm_compute. repeat split. Qed.

Definition pair (i : Fin.t 2) := if Fin.eq_dec i src then LocalImage.files src else FastPair.A.
Definition view := @ImageViews.constant 2 shared.
Definition locate x := match line_at LocalImage.map0 x with
  | Some p => Some (src,p) | None => option_map (fun q => (dst,q)) (line_at (addr FastPair.A) x) end.
Definition blank := ImageEnvironment.Table (fun _ => LocalTable.symbols) []
  (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => origins) 2064.
Definition pointer T := Sites.full pair view [] locate (fun _ => false) T dst.

(** The second file calls through a pointer. Adding the first file's
    unowned function row changes the pointer check from yes to no. *)
Example inventory : match force_pieces (module_code_allocated LocalImage.together), LocalImage.chosen,
    force_pieces (module_code_allocated FastPair.src), List.filter (fam_dynamic_for true FastPair.src) (items FastPair.src) with
  | Some os,[x],Some other,[y] => LocalRule.arm pair LocalImage.unit (fun i => symbol_address (rt (pair i))) view [] src os x = true /\
      pointer blank other y = true /\ pointer LocalTable.T other y = false
  | _,_,_,_ => False end.
Proof. vm_compute. repeat split. Qed.
