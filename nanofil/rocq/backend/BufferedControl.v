(** The caller of [main] keeps a function object and an argument vector
    alive. The two-file image enters [main] at its public packet label,
    calls a worker and sends a second packet to a library. *)
From Backend Require BufferedLabel ResolutionControl NextChoice ImageExtended LinkedSafety.
From Stdlib Require Import List Bool ZArith.
From Backend Require Import SelectRuntime MainFiles MainReplay MainSpace MainAdmission MainInstance
  MainGrants MainLinks MainHonest MainSupply.

Theorem application : ImageExtended.safe_extended files locate units relocate V (NextChoice.links files owner) root first.
Proof.
  destruct (LinkedSafety.checks linked choices H V root first accepted_image) as (Resolve & Place & Providers & Inventory & Checked).
  unfold LinkedSafety.files in *. rewrite MainInstance.same in *.
  exact (BufferedLabel.supplied_image_at_label (extra:=nil) T 0 source lines points 2 accepted choose H ResolutionControl.same patch nil V providers library provide marks root first
    Resolve Place Providers Inventory Checked sound services (runtime root empty_frame) admitted_start eq_refl globals stack_space maps guarded
    (fun p h => False_rect _ h) locals packet child supplied).
Qed.
