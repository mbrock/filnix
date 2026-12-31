(** A call back to the worker could allocate a second local before
    the first one dies. This example checks that the experimental
    graph test rejects that cycle even though both files compile. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine Validate IRNotation.
From Backend Require Import LData SelectLocalSpace Gimso LGraph LIR.
From Backend Require MachineReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
(** This replacement override calls the wrapper again instead of invoking the library helper. *)
Definition loop := ir_fn{ "export" "paint"(P %"q") -> RVoid {
  @"entry": %"a" : A = (Check 0 8 Write 8) %"q";
    (RawStore Wl 0 (Const 29) (Tmp (TAtom "a")));
    call %"again" : L = $"wrap"(P %"q", P %"q") => ret void
} }.
(** A file needs no reserve of its own if none of its functions allocates a local. *)
Definition flat md := forallb (fun it => match it with IFunc f => match local_objects f with [] => true | _ => false end | _ => true end) md.
(** We resolve direct calls through the fixture's links and allow indirect calls to reach every file. *)
Definition graph md :=
  let image := [ma;mb;md] in let nodes := seq 0 3 in
  let module_at i := nth i image [] in
  let destinations i inst := match inst with
    | Call _ (Global n) _ => let ge := mkGenv (module_at i) [] free_res in
      match find_fn ge n with Some (Defined _) => [] | _ =>
        match links ge n with None => [] | Some (_,f) => filter (fun j =>
          existsb (fun it => match it with IFunc g => name_eqb (fn_name f) (fn_name g) | _ => false end) (module_at j)) nodes end end
    | Call _ _ _ | RawCall _ _ _ => nodes | _ => [] end in
  suspended (fun i => negb (flat (module_at i))) (fun i => flat_map (fun it => match it with
    | IFunc f => flat_map (fun blk => flat_map (destinations i) (b_insts blk)) (fn_blocks f)
    | _ => [] end) (module_at i)) nodes.
(** The original image passes, but the new back edge fails the graph test despite successful compilation. *)
Example edge : validated [IFunc loop] /\ family [IFunc loop] = true /\
  compiles_to_amd64 [IFunc loop] (MachineReplay.listing [IFunc loop]) /\
  SelectLocalSpace.budget (local_objects (worker (TAtom "q"))) = 16 /\ flat ma = true /\ flat mb = false /\
  graph mc = true /\ graph [IFunc loop] = false.
Proof.
  split; [vm_compute; easy|]. split; [vm_compute; easy|]. split; [apply MachineReplay.compiled; vm_compute; easy|].
  vm_compute. repeat split.
Qed.
