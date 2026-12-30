(** Can a function that takes a variable number of arguments safely
    read a global from another file? We give the function four pointer
    arguments so that its entry code must put some of them on the stack
    before it calls the function body. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Step
  Amd64Flow Amd64File Amd64Procedure Amd64ProcedureLoop Amd64Compiled Amd64Checks Gimso SelectRuntime SelectRep
  SelectCrossEdge FunctionImage ImageViews SelectImportedExample ViewFiles ViewReady ViewCold LockHeap.
From Backend Require PacketImage PacketRoot ImageOrigin.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Nanofil Require Import IRNotation.
Definition read_g := ir_fn{ "export" "address"(P %"a", P %"b", P %"c", P %"d") -> (RClass P) {
  @"entry": %"cursor" : P = VaArgs #32;
    %"p" : P = Copy $"g" => ret %"p"
} }.
Definition caller := [IFunc read_g].
Definition lines := Eval vm_compute in PacketImage.emitted caller.
Definition address (p : nat) := match p with
  | 43%nat => 50184 | 149%nat => 40960 | 156%nat => 40800
  | 163%nat => sample_address 110 | 174%nat => sample_address 121
  | 178%nat => sample_address 125 | 189%nat => sample_address 136
  | _ => 60000 + 8 * Z.of_nat p end.
Definition names name := match label_pc lines name with
  | Some p => Some (address p) | None => symbols src name end.
Definition runtime := mkLinkage names (fun name v =>
  if String.eqb name PacketImage.promote_name then Some (set_reg S64 RAX 3072 (set_reg S64 RDX 3072 v))
  else None) (fun _ _ => None).
Definition at_addr x := find (fun p => address p =? x) (seq 0 (List.length lines)).
Definition layout : addresses runtime lines.
Proof.
  refine (exact_addresses _ _ address at_addr _ _ (fun _ => None) _ _).
  - intros i Bound. destruct i as [|i]; [vm_compute; easy|].
    assert (All : forallb (fun k => (0 <=? address k) && (address k <? size_modulus S64))
      (seq 0 (List.length lines)) = true) by (vm_compute; reflexivity).
    apply forallb_forall with (x:=S i) in All; [now rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in All|rewrite in_seq; lia].
  - intros x i. split.
    + intro E. apply find_some in E. rewrite in_seq,Z.eqb_eq in E. intuition lia.
    + intros [Bound <-]. assert (All : forallb (fun p => match at_addr (address p) with
        | Some k => Nat.eqb k p | None => false end) (seq 0 (List.length lines)) = true) by (vm_compute; reflexivity).
      apply forallb_forall with (x:=i) in All; [|rewrite in_seq; lia].
      destruct (at_addr _) as [k|]; [apply Nat.eqb_eq in All; now subst|discriminate].
  - discriminate.
  - intros name i At. cbn [runtime symbol_address]. unfold names. now rewrite At.
Defined.
Definition environment := mkGenv caller [(key,mkPtr 64 (object_cap (global_id 64) false))] (fun _ _ => None).
Definition files i := if consumer i then File caller lines runtime layout environment (fun _ => None) else ViewCold.files dst.
Definition locate x := match at_addr x with
  | Some p => Some (src,p) | None => option_map (fun p => (dst,p)) (index dst x) end.
Definition reloc i := symbol_address (SelectCrossEdge.rt (files i)).
Definition data x := if x <? 128 then bytes cold x else match x with
  | 32272 | 36112 => 5
  | 40960 | 40968 => 16 | 40961 | 40969 => 160 | 40974 => 131
  | 40800 => 136 | 40801 => 234
  | 3056 => 32 | 3057 => 12 | 3070 => 2
  | 131400 => 93 | 131408 => 71 | _ => bytes cold x end.
Definition input := mkMachine (fun r => match r with RSP => 131400 | RDI => 128 | RSI => 40976 | RDX => 32
  | RBX => 11 | R12 => 12 | R13 => 13 | _ => 0 end) (fun _ => false) data (fun _ => true).
Definition origin := mkFunctionCall (impl_symbol 0 "address") read_g (repeat PacketImage.null 4) memory input.
Definition D := Footprint (fun x => x = 131408) (fun _ _ => False).
Definition world_at i := configured true i D.
Example boundary : private D 131408 /\ lent origin 131408 /\ ~ lent (ImageOrigin.lender origin) 131408.
Proof. split; [reflexivity|]. split; [left; vm_compute; easy|]. rewrite ImageOrigin.lender_loan. vm_compute. intuition discriminate.
Qed.
Example built_caller : validated caller /\ compiles_to_amd64 caller lines.
Proof. split; [vm_compute; reflexivity|]. vm_compute. eexists. repeat split. Qed.
