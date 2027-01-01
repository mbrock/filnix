(** The two runs differ only in the tag stored at offset sixteen.
    The matching tag must fall through. The zero tag must skip the
    fast instruction and jump to the generic label. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File SelectFastGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition lines := compare_lines 7 "generic" ++ [ins0 "ret" []; Label (LSym "generic"); ins0 "ret" []].
Definition runtime := mkLinkage (fun n => option_map Z.of_nat (label_pc lines n)) (fun _ _ => None) no_stops.
Definition link : addresses runtime lines.
Proof.
  refine (exact_addresses runtime lines Z.of_nat (fun x =>
    if (0 <=? x) && (x <? 6) then Some (Z.to_nat x) else None) _ _ (fun _ => None) _ _).
  - intros pc H. change (pc < 6)%nat in H. change (0 <= Z.of_nat pc < 2^64). lia.
  - intros x pc. change (List.length lines) with 6%nat. destruct (_ && _) eqn:E.
    + rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E. split; [intros H; injection H; lia|intros H; f_equal; lia].
    + rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge in E. split; [discriminate|lia].
  - discriminate.
  - intros n pc H. cbn [runtime symbol_address]. now rewrite H.
Defined.

Definition start tag := set_reg S64 RCX 4096 (mkMachine (fun _ => 0) (fun _ => false)
  (write_at S64 (fun _ => 0) 4112 tag) (fun _ => true)).
Definition branch tag :=
  let step pc u := match nth_error lines pc with
    | Some line => file_step link (fun _ => false) pc line u | None => None end in
  match step 0%nat (start tag) with
  | Some (Go 1%nat,v) =>
    match step 1%nat v with
    | Some (Go 2%nat,z) => option_map fst (step 2%nat z)
    | _ => None end
  | _ => None end.

Example wrong_branch :
  branch 7 = Some (Go 3%nat) /\ branch 7 <> Some (Go 5%nat) /\
  branch 0 = Some (Go 5%nat) /\ branch 0 <> Some (Go 3%nat).
Proof. vm_compute. repeat split; discriminate. Qed.
