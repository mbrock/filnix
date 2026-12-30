(** The consumer starts with an empty cache. The provider can therefore
    enter the lock helpers on the first call to its [[getter]]. The
    provider exports writable data, so a read-only import must fail. *)
From Backend Require Import SelectRuntime ImageViews ViewFiles ViewCold LockHeap LockReady.
From Backend Require DirectProvider LockHelpers LockSites LockLinks LockRequest.
Import PublishedData.

Example shared : DirectProvider.check files locate reloc views2 src key = true /\
  DirectProvider.row files locate views2 src dst 153 key pair true = false /\
  DirectProvider.row files locate views2 src dst 153 key pair false = true.
Proof. vm_compute. repeat split. Qed.

Theorem available : FunctionImage.entry files locate reloc caller_world src origin /\
  DirectProvider.contract files locate reloc views2 src empty_frame origin.
Proof.
  split; [exact LockRequest.consumer_entry|].
  intros n j q _ [Ne [Label _]] [(b & _ & _ & Bad & _)|(g & [Copy _] & _)]; [discriminate|].
  destruct (ViewFiles.cases j) as [->| ->]; [contradiction|].
  destruct (ViewReady.copied _ _ Copy) as [_ ->].
  change (Some 153 = Some q) in Label. injection Label as <-.
  split; [apply LockHelpers.runtime; intros x Bad; contradiction|exact (LockSites.sites empty_frame origin above)].
Qed.
