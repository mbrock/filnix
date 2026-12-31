(** The override returns with the worker's local intact. The worker
    then releases the same object and restores the full reserve. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine Identity.
From Backend Require Import SelectRep SelectLocalSpace SelectRuntime OpenIR LData LMachine LIR LPath LBank LRun.
From Backend Require LinkedIR History SelectLibraryLocals.
Import ListNotations.
Local Open Scope Z_scope.
(** The reserve accounts for the worker's own object and the remaining machine stack allowance. *)
Example reserve : LIR.budget = SelectLocalSpace.budget (local_objects (worker (TAtom "q"))) +
  Z.max 0 (stack input - (limit input - stack_slack)).
Proof. vm_compute. reflexivity. Qed.
(** The linked return supplies the memory in which the worker both recovers its pointer and refunds its space. *)
Theorem same_return w cs : LinkedIR.accepted (LinkedIR.E_link links) gb ps [WPtr q] mw RetVoid m73 /\
  History.paid w mw m73 /\ SelectLibraryLocals.scoped cs mw m73 /\ invalidate_locals own m73 = Some out /\
  History.paid w m0 out /\ room (lo,hi) out LIR.budget.
Proof.
  split.
  - split; [exact crossing|]. intro R. constructor.
    + destruct library as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bytes & _). exact Bytes.
    + exists []. reflexivity.
    + exact R.
    + apply persists_same. reflexivity.
    + split; [intros b r E _; exact E|intros b r E F; change (object_region b (m_regions mw) = Some r) in F; congruence].
  - split; [apply History.same; reflexivity|]. split; [apply scoped|]. split; [reflexivity|]. split; [apply paid|apply refund].
Qed.
