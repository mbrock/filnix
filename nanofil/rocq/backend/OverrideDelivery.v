(** The callee has one block and no calls. Every delivery therefore
    binds nine in the caller and leaves the original memory intact. *)
From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Word Located LocatedAllocation Gimso OpenIR OpenLocated
  OpenReplay SelectRuntime SelectDriver SelectTerms SelectRep SelectStack SelectImportResult SelectNine
  SelectStubExample SelectLinkExample SelectCrossImage SelectCrossExample SelectCrossPair OverrideExample
  OverrideEntries OverrideBranch OverrideArgument.
From Backend Require OverrideRequest OverrideReplay ImagePolicy LinkedIR.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition child_at pt z := mkConfig (mkFrame SelectNine.Body.nine args [] None pt) [] ArenaEntry.m z.
Definition last := Exec start [] (JRet (Const 9)).
Inductive child_stage : config -> Prop :=
| first z : child_stage (child_at (Enter start None) z)
| second z : child_stage (child_at last z).

Lemma child_step c d : open_step E leaf_env c d -> child_stage c -> child_stage d.
Proof.
  intros Move Stage. destruct Move as [c d Core|c s xs o t e Site _ _ _].
  1: destruct Core as [c d Step|c q k b Step _].
  - destruct Stage; [|discriminate]. unfold Semantics.step in Step.
    cbn [child_at c_frame fr_at c_fuel] in Step. destruct (z =? 0); [discriminate|]. injection Step as <-. constructor.
  - destruct Stage; [|discriminate]. unfold Semantics.step in Step.
    cbn [child_at c_frame fr_at c_fuel] in Step. destruct (z =? 0); discriminate.
  - destruct (site_instruction _ _ _ Site) as (_ & i & At & _). destruct Stage; discriminate.
Qed.

Definition accepted := LinkedIR.accepted E ge edge [WInt 0] ArenaEntry.m (Ret (WInt 9)) ArenaEntry.m.
Lemma delivered u hs v : ImagePolicy.delivery pair shared SelectCrossPair.lookup source_id 33 u edge binding
  [WInt 0] ArenaEntry.m (OverrideRequest.frame hs) OverrideRequest.saved_bytes v -> accepted.
Proof.
  intros (o & m & (fr & z & ir & K & ro & arr & Fr & Neg & Run & _ & End & Same & Free & _) & Accept).
  change (Some (mkFrame SelectNine.Body.nine args [] None (Enter start None)) = Some fr) in Fr. injection Fr as <-.
  assert (Stage : child_stage ir).
  { change (open_reachable E leaf_env (child_at (Enter start None) z) ir) in Run.
    assert (Begin : child_stage (child_at (Enter start None) z)) by constructor.
    clear -Run Begin. revert Begin. induction Run; eauto using child_step. }
  clear Run. destruct Stage as [fuel|fuel].
  - unfold final,Semantics.step in End. cbn [child_at c_frame fr_at c_fuel] in End.
    destruct (fuel =? 0) eqn:Zero; [|discriminate]. injection End as <-.
    contradiction.
  - change (Done (Ret (WInt 9)) = Done o) in End. injection End as <-.
    change (Some ArenaEntry.m = Some m) in Free. injection Free as <-. exact Accept.
Qed.

Definition before st z := mkLConfig (mkLFrame f st [] None invoke) [] ArenaEntry.m z.
Definition installed st v (h : home) := match h with
  | HReg Regs.HR10 => CNarrow 9
  | _ => refresh st v h end.
Definition after st z v := resume_at (before st z) edge ArenaEntry.m (installed st v).
Lemma bind st z hs : accepted ->
  map_option (arg_x ge (view (lo_place lo f) st)) (site_args edge) = Some [WInt 0] ->
  let v := snd (OverrideReplay.replay 35 hs) in
  open_lstep (LinkedIR.accepted E) ge lo (before st z) (after st z v).
Proof.
  intros Accept Args v. refine (bind_one (LinkedIR.accepted E) md ge (before st z) edge [WInt 0]
    ArenaEntry.m v _ Args (installed st v) (TAtom "y") W (WInt 9) (WInt 9) eq_refl Accept eq_refl _ _ _ _).
  - left. repeat split.
  - vm_compute. right. now left.
  - change (forall t, In (TAtom "y",t) [(TAtom "x",W);(TAtom "y",W)] -> t = W).
    intros t [Bad|[Eq|[]]]; [discriminate|now injection Eq].
  - vm_compute. reflexivity.
  - intros [r| |] Free; try reflexivity. destruct r; try reflexivity. exfalso. apply Free. left. vm_compute. reflexivity.
Qed.
