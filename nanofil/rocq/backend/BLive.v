(** A fixed function allocates a local object and returns through its
    [[fast-generic-convention|adapter]]. The IR run shows why the two
    memories in the return contract cannot be the same. *)
From Stdlib Require Import List String ZArith Lia Bool Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Validate ExternalMachine ExternalCalls Identity IRNotation.
From Backend Require Import LData LMachine LIR LPath OpenIR SelectLocalSpace InitialCaps Gimso SelectRep Amd64Procedure SelectTerms.
From Backend Require BufferEntry MachineReplay SelectFamilies Ledger.
From Backend Require BTied SharedExit FixedActivation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition f := ir_fn{ "export" "owner"() -> RVoid { @"entry": alloca "cell" 8 => ret void } }.
Definition md := [IFunc f].
Definition ge := mkGenv md globals free_res.
Definition ownerCall := mkFunctionCall ".Lowner..generic" f [] m0 input.
Definition pre := allocated m0 (local_req 8) lo.
Definition post := match invalidate_locals own pre with Some t => t | _ => pre end.
Example compiled : validated md /\ family md = true /\ compiles_to_amd64 md (MachineReplay.listing md) /\ FixedActivation.fixed_buffer ownerCall = true.
Proof. split; [vm_compute; easy|]. split; [vm_compute; easy|]. split; [apply MachineReplay.compiled; vm_compute; easy|reflexivity]. Qed.
Lemma run E : exists fr ir, call_frame f [] = Some fr /\ ir_runs E ge (mkConfig fr [] m0 (-1)) ir /\
  c_callers ir = [] /\ final ge ir RetVoid /\ c_mem ir = pre /\ fr_locals (c_frame ir) = own /\
  invalidate_locals (fr_locals (c_frame ir)) (c_mem ir) = Some post.
Proof.
  do 2 eexists. split; [reflexivity|]. split.
  - unfold ir_runs,open_reachable. core m0. eapply rt_trans; [apply rt_step,open_core; eapply step_fresh with (base:=lo); [reflexivity|exact fresh0]|]. apply rt_refl.
  - repeat split; reflexivity.
Qed.
Lemma changed : object_region cell (m_regions pre) = Some (mkRegion cell (lo+8) Stack Live) /\
  object_region cell (m_regions post) = Some (mkRegion cell lo Stack Freed) /\ pre <> post /\ invalidate_locals own pre <> Some pre.
Proof. split; [reflexivity|]. split; [reflexivity|]. assert (D : pre <> post) by (intro Eq; apply (f_equal (fun m => object_region cell (m_regions m))) in Eq; vm_compute in Eq; discriminate). split; [exact D|]. change (Some post <> Some pre). congruence. Qed.
Theorem project E w k v : BTied.returned E w ge ownerCall k v RetVoid pre ->
  exists t fr fuel ir, SharedExit.result E w ge ownerCall k v RetVoid t /\ Ledger.account w m0 t /\
    call_frame f [] = Some fr /\ fuel < 0 /\ ir_runs E ge (mkConfig fr [] m0 fuel) ir /\ final ge ir RetVoid /\
    c_mem ir = pre /\ invalidate_locals (fr_locals (c_frame ir)) pre = Some t /\ (fr_locals (c_frame ir) = own -> t = post /\ t <> pre).
Proof.
  intros (t & T & Bank). pose proof (BTied.forget _ _ _ _ _ _ _ _ _ T) as Result.
  destruct T as [(fr & fuel & ir & K & ro & arr & Frame & Neg & Run & _ & Final & _ & Eq & Pop & _) _].
  exists t,fr,fuel,ir. rewrite Eq in Pop. do 8 (split; [easy|]). intro Names. rewrite Names in Pop.
  change (Some post = Some t) in Pop. injection Pop as <-. split; [reflexivity|]. exact (not_eq_sym (proj1 (proj2 (proj2 changed)))).
Qed.
