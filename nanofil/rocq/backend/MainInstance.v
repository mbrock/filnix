(** A two-file program enters [main] through its public label with a caller
    that keeps the argument vector alive. The image passes the checker
    and meets the contracts with no private library [[root|roots]].

    A real process needs more than the argument vector. The runtime
    must identify the [[handle|handles]] it issued, and Linux must back
    the stack as it grows. A snapshot alone establishes neither fact. *)

From Stdlib Require Import List Bool ZArith Eqdep_dec Lia.
From Backend Require Import SelectRuntime SelectTerms SelectCrossEdge ImageViews MainFiles MainReplay MainSpace MainAdmission.
From Backend Require CheckedStart EntryLoader Frozen MainLaws NextChoice Joint ImageExtended LinkedSafety.
From Backend Require EntryBacking EntrySeparation.
From Backend Require Import MainGrants MainHonest MainSupply.
From Backend Require BufferedOrigin FixedActivation LinkedStack LinkedFrames LinkedSupply.
Import ListNotations.
Local Open Scope Z_scope.

Lemma on_stack : LinkedStack.on_stack raw V providers root first.
Proof.
  apply LinkedFrames.on_stack; [reflexivity|exact stack_space|..].
  - exact (fun i => runtime i empty_frame).
  - intros i c n v t [_ ->] _ Call. injection Call as <-. intros; now split.
Qed.
Lemma child : Joint.RuntimeAtChild raw units V providers locate relocate root first.
Proof. apply LinkedStack.child. exact on_stack. Qed.
Lemma supplied : Joint.Supply raw units V providers locate relocate library provide marks root first.
Proof.
  apply LinkedSupply.supply; [exact on_stack|exact guarded| | |exact logging].
  - intros i c n v Loan. exact Loan.
  - intros i n Bad. discriminate.
Qed.
Lemma same : LinkedSafety.accepted linked choices H V first accepted_image = accepted.
Proof. apply (UIP_dec bool_dec). Qed.

Definition frames : list Frozen.frame := [(132504,0,3200,3264,[2;0;0],[b;12288])].
Definition keys := Frozen.retained objects frames [] [].

(** The caller keeps the function object and the argument vector in
    two slots. The checker follows those slots from the saved frame. *)
Lemma checked : CheckedStart.check linked choices H V root objects [] payload initial
  (call_label first) main argc argv accepted_image [] keys argv frames [] 2064
  (EntryLoader.descriptors T O) [b;bw;4096] (fun _ => initial) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem instance : ImageExtended.safe_extended files locate units relocate V (NextChoice.links files owner) root first.
Proof.
  pose proof (CheckedStart.safe linked choices H V root objects [] payload initial (call_label first)
    main argc argv accepted_image [] O keys argv frames [] 2064 (EntryLoader.descriptors T O)
    [b;bw;4096] (fun _ => initial) eq_refl checked (EntryLoader.view T O model)) as Apply.
  unfold LinkedSafety.files in Apply. change (LinkedSafety.accepted linked choices H V _ accepted_image)
    with (LinkedSafety.accepted linked choices H V first accepted_image) in Apply. rewrite same in Apply.
  refine (Apply _ (fun k i bad => False_rect _ bad) start eq_refl eq_refl MainLaws.writes _ _
    (fun a bad => False_rect _ bad) sound
    (from_start root empty_frame) maps guarded child supplied).
  - apply (EntryBacking.from_ranges initial [(0,2^47-16)]); [|reflexivity].
    intros a z [Eq|Bad] x X; [|contradiction]. injection Eq as <- <-.
    change ((x <? 2^47-16) = true). apply Z.ltb_lt. lia.
  - discriminate.
  - intros t u Rep K flag ar Heap Auth x Held _ X.
    exact (proj2 (EntrySeparation.unused _ _ _ _ _) (stack_space t u Rep K flag ar Heap Auth x X) Held).
Qed.
Lemma room : BufferedOrigin.room (program (files root)) first.
Proof.
  pose proof (FixedActivation.initial _ _ _ admitted_start) as Entry.
  exact (proj2 (proj1 (proj2 (FixedActivation.activation _ _ _ _ Entry eq_refl)))).
Qed.
