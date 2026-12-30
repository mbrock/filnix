(** We link a caller first to one definition and then to two competing
    definitions. Each file still compiles at a separate address, so
    the symbol check must catch the conflict. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Syntax.
From Nanofil Require IRNotation.
From Backend Require Import Asm Amd64Compiled Amd64AuditCompiler ImageEnvironment.
From Backend Require Regs ImageLines.
From Backend Require Resolution ImageBuild Placement ReplayControl PlacementControl.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module Provider.
Import IRNotation.
Definition md := [IFunc ir_fn{ "export" "inner"(P %"p") -> (RClass P) {
  @"start": => ret %"p"
} }].
End Provider.
Definition source i := if Nat.eqb i 0 then PlacementControl.md else Provider.md.
Definition provider_text := Eval vm_compute in match force_pieces (Regs.module_code_allocated Provider.md) with
  | Some os => output_lines os | None => [] end.
Definition text i := if Nat.eqb i 0 then PlacementControl.text else provider_text.
Definition points ls i := ReplayControl.mark (ls i) (Pos.of_nat (1+1024*i)).
Definition names ls i := let code := ls i in let xs := points ls i in
  flat_map (fun p => match nth_error code p with
  | Some (Label (LSym n)) => [(n,ImageLines.offset xs (S p))]
  | _ => [] end) (seq 0 (List.length code)).
Definition symbols ls := Table (names ls) [] (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 16.
Definition same (_ : nat) := O.
Definition route (x : Z) i := if Nat.eqb i 0 then [(PlacementControl.shared,x)] else [].
Definition target := match symbol (symbols text) 1 "pizlonatedFIP1073_inner" with Some x => x | _ => 0 end.
Definition static src ls n rows := ImageBuild.check (symbols ls) 0 src ls (points ls) n &&
  Placement.check (symbols ls) 0 src ls (points ls) n same (Resolution.resolve (symbols ls) rows) [].
Definition link ls n rows := Resolution.check (symbols ls) 0 ls (points ls) n same rows (fun _ _ => None).

Example override : (0 <? target) = true /\ static source text 2 (route target) = true /\
  link text 2 (route target) = true /\ link text 2 (route (target+1)) = false /\
  link text 2 (fun _ => []) = false.
Proof. vm_compute. repeat split. Qed.
Example competing : static source text 3 (route target) = true /\ link text 3 (route target) = false.
Proof. vm_compute. repeat split. Qed.

(** Two readers of the same weak name must agree within a link unit.
    They may use different copies in separate units. *)
Definition readers (_ : nat) := PlacementControl.text.
Example weak_conflict : static (fun _ => PlacementControl.md) readers 2 (fun _ => []) = true /\
  link readers 2 (fun _ => []) = false /\
  Resolution.check (symbols readers) 0 readers (points readers) 2 (fun i => i) (fun _ => []) (fun _ _ => None) = true.
Proof. vm_compute. repeat split. Qed.
Example shared : Resolution.check (PlacementControl.inventory PlacementControl.points) 0 readers
  PlacementControl.points 2 same (fun _ => []) (fun _ _ => None) = true.
Proof. vm_compute. reflexivity. Qed.
Example absent : Resolution.resolve (symbols text) (route target) 0 "absent" = None /\
  link text 2 (fun i => ("absent",target) :: route target i) = false /\
  link text 2 (fun i => route target i ++ route (target+1) i) = false.
Proof. vm_compute. repeat split. Qed.

(** An outside definition needs a helper at its address in each reader.
    The local weak entry may still live at a different address. *)
Definition outside := Table (fun i => ("helper",8192) :: names readers i) []
  (fun _ _ n => n) (fun _ => None) (fun _ => false) (fun _ => []) 16.
Definition bind := Resolution.check outside 0 readers (points readers) 2 same
  (fun _ => [(PlacementControl.shared,8192)]).
Example external : ImageBuild.check outside 0 (fun _ => PlacementControl.md) readers (points readers) 2 = true /\
  bind (fun _ _ => Some "helper") = true /\ bind (fun _ _ => None) = false /\
  bind (fun i _ => if Fin.eqb i (@Fin.F1 1) then Some "helper" else None) = false.
Proof. vm_compute. repeat split. Qed.
