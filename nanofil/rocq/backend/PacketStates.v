(** We run the sender up to its call and record the state that the
    adapter receives. The saved frame starts just above the return address. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime PacketPlacement PacketSpace PacketLinks PacketFirst.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Fixpoint run n i pc v := match n with
  | O => v
  | S n' => match nth_error (code (pair i)) pc with
    | Some (Label (LSym _)) => run n' i (S pc) v
    | Some (Ins op suf args) => match step pair locate relocate i pc quiet (Ins op suf args) v with
      | Some (next j q _,t) => run n' j q t | _ => v end
    | _ => v end end.
Definition getter_input := run 94 src 5 input.
Definition getter_answer := run 4 src 201 getter_input.
Definition u := run 56 src 202 getter_answer.
Definition p := 296%nat.
Definition q := 54%nat.
Definition r := 48%nat.
Definition k := address_of caller (S p).
Definition child := invoke binding xs m u k.
Definition start := call_machine child.
Definition site := mkCallSite (TAtom "entry") CVoid name args [] JRetVoid.
Definition D' := Footprint (fun x => 132064 <= x < 132432) (fun _ _ => False).
Definition F := Context input (lent first) k [132376] D' (plain (fun _ => False)) (fun _ => false) (arrays_of start) [].
Definition W := rebind shared D'.
Definition E := LinkedIR.E_link lookup.
Definition t := snapshot_values xs 16 (allocated m (heap_req 16 72) 16).
Definition block_ok v n := forallb (fun j => let x := 2048 + 256*Z.of_nat n + Z.of_nat j in
  bytes v x =? PacketImage.image x) (seq 0 256).
Lemma checked v : forallb (block_ok v) (seq 0 168) = true -> (forall x, mapped v x = true) -> fixed v.
Proof.
  intros Check Map x I. split; [|apply Map].
  pose proof (Z.div_mod (x-2048) 256 ltac:(lia)) as Eq. pose proof (Z.mod_pos_bound (x-2048) 256 ltac:(lia)) as Bound.
  apply forallb_forall with (x:=Z.to_nat ((x-2048)/256)) in Check; [|rewrite in_seq; lia].
  unfold block_ok in Check. apply forallb_forall with (x:=Z.to_nat ((x-2048) mod 256)) in Check; [|rewrite in_seq; lia].
  rewrite !Z2Nat.id,Z.eqb_eq in Check by lia. replace (2048 + 256*((x-2048)/256) + (x-2048) mod 256) with x in Check by lia. exact Check.
Qed.
Lemma fixed_u : fixed u.
Proof. apply checked; [vm_compute; reflexivity|intro; reflexivity]. Qed.
Lemma fixed_start : fixed start.
Proof.
  intros x I. split; [|reflexivity]. transitivity (bytes u x); [|apply fixed_u; exact I].
  change (write_at S64 (bytes u) 132056 k x = bytes u x). apply write_bytes_outside. change (x < 132056 \/ 132056+8 <= x). lia.
Qed.
Lemma high_D : high D'.
Proof. intros x [L _]. lia. Qed.
