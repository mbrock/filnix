(** A public adapter returns to the address on its caller's stack.
    Its private entry has a different return address, which never
    appears as the destination of a completed packet delivery. *)
From Backend Require Import Amd64Procedure SelectRep SelectRouting.
From Backend Require SelectCall SelectFileExit ProviderDelivery PacketRoot SelectRun BufferEntry.
From Stdlib Require Import Relations.

(** A fixed caller may also report a fault in a data object. The adapter
    needs the heap and register witnesses even on a failing access. *)
Definition checked E w ge c why v o m := match why with
  | AccessFailure => SelectRep.result AccessFailure v o m
  | _ => ProviderDelivery.result E w ge c why v o m
  end.

Lemma local E w ge : SelectCall.local_exit (checked E w ge).
Proof.
  split.
  - intros c j v o m [Done _]. unfold PacketRoot.result in Done.
    destruct (PacketRoot.adapter c).
    + destruct Done as [(fr & fuel & ir & K & ro & arrays & _ & _ & _ & _ & _ & _ & _ & _ & Eq & _) _].
      exact Eq.
    + exact (proj1 (SelectFileExit.local_result E w ge) c j v o m Done).
  - intros c d v o m Done. exact Done.
Qed.

Lemma provider {rt code} {a : Amd64File.addresses rt code} (mode : routing a) E w ge lo cut rep c stop l pc u :
  run_by mode (OutsideStep:=E) BufferEntry.owned (checked E w ge) ge lo cut rep c stop l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge lo cut rep c stop l pc u.
Proof.
  intro Run. apply as_tree in Run. apply as_tree.
  refine (SelectRun.carry_path a E E _ _ (checked E w ge) _ ge lo c cut rep rep l stop l pc u
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) _ Run (rt_refl _ _ _)).
  intros last why v o _ Done. destruct why; try exact Done.
  split; [|discriminate]. unfold PacketRoot.result. destruct (PacketRoot.adapter c); [exact Done|].
  split; [now left|discriminate].
Qed.
