(** The caller passes no data pointer to the service. The service writes
    the private cell through its registered root. Since the store changes
    no regions, the caller recovers its reservation without a new grant. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import OpenIR LinkedIR ReplayWitness ServiceControl ServiceReplayControl.
From Backend Require ServiceBoundary LinkedRows History Ledger OpaqueService.
Import ListNotations.
Local Open Scope Z_scope.

Definition route : links := fun _ n => if name_eqb n (fn_name worker) then Some (g,worker) else None.

Lemma environments : LinkedRows.environments route.
Proof.
  intros caller n dst f. unfold route. destruct (name_eqb _ _); [|discriminate].
  intros [= <- <-]. split; [reflexivity|]. split; [intros s p []|].
  intros x m r t Bytes Free a. rewrite (proj1 (free_res_retention _ _ _ _ Free)). apply Bytes.
Qed.

Example nested_boundary w caller :
  LinkedIR.accepted (ServiceBoundary.effect [root] save route) caller site [fn;WInt 13] heap (Ret (WInt 42)) written /\
  History.paid w heap written /\ load_bytes written 64 4 = 13.
Proof.
  destruct (crossing_replayed route caller eq_refl) as [Run Store].
  assert (Eff : ServiceBoundary.effect [root] save route caller site [fn;WInt 13] heap (Ret (WInt 42)) written).
  { exists [(g,heap,event1)],1%nat. exact Run. }
  split; [|exact (conj (History.same w heap written eq_refl) Store)].
  split; [exact Eff|]. intros [_ Empty].
  refine (ServiceBoundary.E_link_boundary_roots _ _ _ _ _ _ _ _ _ environments Eff _ Empty fit _).
  - intros a. cbn [heap m_bytes]. lia.
  - exists [WInt 42]. repeat split; cbn; lia.
Qed.

Example stamped w : exists ir e, c_mem ir = heap /\ OpaqueService.returns [root] save g ir event1 e /\
  (forall R, ServiceLink.edge [root] save R g [(g,heap,event1)] ir (OpaqueService.resume_ir ir event1 e)) /\
  Ledger.account w heap written.
Proof.
  destruct reply_step as (s & _ & _ & e & _ & Reply & _).
  eexists _,e. split; [|split; [exact Reply|]].
  - reflexivity.
  - refine (ServiceBoundary.service_account _ _ w heap _ _ _ _ _ Reply _).
    + exact (Ledger.start w heap).
    + exact (History.same w heap written eq_refl).
Qed.
