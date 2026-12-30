(** The caller prepares the packet on lines 30 through 32. Only
    line 33 transfers control to the other file. The caller tests
    the returned status before copying the result on line 36. *)
From Stdlib Require Import List String Bool ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require ImageViews.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Machine Amd64Memory Amd64Word Amd64Step Amd64Flow
  Amd64File Amd64Procedure Amd64ProcedureLoop Located LocatedAllocation Gimso SelectRuntime SelectDriver SelectRep
  SelectFile SelectInv SelectRouting SelectFamilies SelectImportRoots OpenIR OpenLocated OpenReplay
  SelectStubExample SelectLinkExample SelectCrossRun SelectCrossImage SelectCrossExample SelectCrossPair
  OverrideExample OverrideSupply OverrideEntries OverrideBranch OverrideArgument OverrideDelivery OverrideFrame.
From Backend Require OverrideRequest OverrideReplay ImagePolicy LinkedIR FunctionImage SelectRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma fuel_negative l p u : phase shared md os caller call l p u -> lc_fuel l < 0.
Proof.
  intro Phase. destruct Phase as [inner fr st cs z pc v Fr Load Seed [_ [[_ [_ ->]]|[Neg _]]] At|
    l pc v (_ & _ & Neg & _) State Start|l pc v rc d S [[_ [_ [Neg _]]] _] N|
    inner f b st cs z pc v (_ & _ & _ & _ & Neg & _)]; [reflexivity|exact Neg|exact Neg|exact Neg|exact Neg].
Qed.

Section Image.
Context (Linked : FunctionImage.image_linked pair locate units relocate)
  (Services : FunctionImage.services_at pair locate (ImageViews.constant shared) source_id).
Let r := routed Linked Services.
Let current := inv_by shared md os caller ge false r.
Let tree := SelectRun.tree caller E (policy_of r) FileCall.owned OverrideBranch.result ge lo call (cuts os md) (rep os md current).
Let prefix := SelectRouting.reaches r call.

Lemma resume st z u v : current call (before st z) 30 u ->
  map_option (arg_x ge (view (lo_place lo f) st)) (site_args edge) = Some [WInt 0] ->
  accepted -> prefix 37 v -> exists m, open_lreachable E ge lo (before st z) m /\ tree (cuts os md 37) m 37 v.
Proof.
  intros [Ready Outside Origin Path Replay Back Phase Roots Program Live Spare] Args Accept (log & Run & _).
  destruct (OverrideReplay.checkpoint _ _ _ Run eq_refl) as (hs & Eq & _).
  assert (State : OverrideRequest.result hs = v) by exact (f_equal (@snd _ machine) Eq). subst v.
  set (v := OverrideRequest.result hs). set (l := before st z). set (m := after st z v).
  pose proof Program as (V & P & R & Env).
  destruct (open_replay_import E shared md ge call l m edge [WInt 0] (Ret (WInt 9))
    V P R Env Ready Replay (OverrideDelivery.bind st z hs Accept Args) Accept) as (Move & Step & After).
  exists m. split; [now apply rt_step|]. change (tree true m 37 v). apply SelectRun.leaf.
  pose proof (at_return st z v) as Site. split; [now exists terminator|].
  constructor; [exact Ready|exact Outside|exact Origin| |exact After| | | |exact Program| |exact Spare].
  - destruct Path as (fuel & init & first & Neg & Start & Past). exists fuel,init,first.
    split; [exact Neg|]. split; [exact Start|]. eapply rt_trans; [exact Past|now apply rt_step].
  - intros x X. reflexivity.
  - apply running.
    + split; [reflexivity|]. split; [reflexivity|]. split; [exact (fuel_negative _ _ _ Phase)|intros; discriminate].
    + exists input. exact (recovered hs st z).
    + exists terminator. split; [exact (proj1 Site)|vm_compute; reflexivity].
  - apply roots_after. refine (import_cut LinkedIR.E_boundary shared md ge call l edge (installed st v) ArenaEntry.m Program Ready Path _).
    eexists. split; [reflexivity|now left].
  - intro Bad. apply False_rect,Bad. reflexivity.
Qed.

Definition stack_ok (a : option (Z * Z * rights)) := match a with
  | None => True
  | Some (q,n,need) => 98304 <= q /\ q+n <= 131408 /\ (need = Write -> q+n <= 131400) end.

Definition local (p : nat) := match nth_error SelectStubExample.code p with
  | Some (Ins op suf args as x) => forall hs, let u := snd (OverrideReplay.replay (OverrideReplay.count p) hs) in
    SelectRun.leaves (policy_of r) x u = false /\
    (forall h, option_map fst (file_step caller h p x u) = Some (Go (S p))) /\
    match file_decode SelectStubExample.code x with
    | Some (Basic o) => stack_ok (attempted (Basic o) u)
    | _ => False end
  | _ => False end.

Lemma lines : Forall local [30%nat;31%nat;32%nat;34%nat;35%nat;36%nat].
Proof.
  repeat apply Forall_cons. all: try apply Forall_nil.
  all: intro hs; split; [reflexivity|]; split; [intro h; vm_compute; reflexivity|].
  all: vm_compute; repeat split; discriminate.
Qed.

Lemma walk p l u : In p [30%nat;31%nat;32%nat;34%nat;35%nat;36%nat] ->
  OverrideReplay.early p = true -> prefix p u ->
  (forall v, prefix (S p) v -> exists m, open_lreachable E ge lo l m /\ tree (cuts os md (S p)) m (S p) v) ->
  tree false l p u.
Proof.
  intros InP Check Run Next. pose proof (proj1 (Forall_forall _ _) lines p InP) as Line.
  unfold local in Line. destruct (nth_error SelectStubExample.code p) as [[| |op suf args|]|] eqn:At;
    try exact (False_rect _ Line).
  destruct Run as (log & Reach & Depth). destruct (OverrideReplay.checkpoint _ _ _ Reach Check) as (hs & Eq & _).
  assert (State : snd (OverrideReplay.replay (OverrideReplay.count p) hs) = u) by exact (f_equal (@snd _ machine) Eq).
  specialize (Line hs). rewrite State in Line. destruct Line as (Here & GoTo & Safe).
  eapply SelectRun.local_step; [exact At| |exact Here| | |].
  - left. destruct (file_decode _ _) as [[o| |]|] eqn:Decode; try exact (False_rect _ Safe).
    exists (Basic o). split; [exact Decode|]. intros q n need Attempt. apply file_attempted_basic in Attempt.
    rewrite Attempt in Safe. left. left. exact Safe.
  - intros h j v _ Step. specialize (GoTo h). rewrite Step in GoTo. injection GoTo as ->.
    apply Next. exact (proj2 (proj2 (ImagePolicy.extend pair locate units relocate shared SelectCrossPair.lookup source_id))
      call p u op suf args h (S p) v (ex_intro _ log (conj Reach Depth)) At Here Step).
  - intros h why v _ Step. specialize (GoTo h). rewrite Step in GoTo. discriminate GoTo.
  - intros h _. specialize (GoTo h). destruct (file_step _ _ _ _ _) as [[a v]|]; [now exists a,v|discriminate GoTo].
Qed.

Lemma transfer l u : prefix 33 u ->
  (forall v, accepted -> prefix 34 v -> tree false l 34 v) -> tree false l 33 u.
Proof.
  intros (log & Run & _) Next.
  destruct (OverrideRequest.actual_call log u Run) as (Push & hs & Offer).
  assert (At : nth_error SelectStubExample.code 33 = Some (Ins "call" None [OSym (ELit (LSym OverrideExample.symbol))])) by reflexivity.
  eapply SelectRun.transfer; [exact At| |reflexivity|exact (conj Push Offer)|].
  - destruct (OverrideReplay.checkpoint _ _ _ Run eq_refl) as (bits & Eq & _).
    assert (State : snd (OverrideReplay.replay 19 bits) = u) by exact (f_equal (@snd _ machine) Eq).
    rewrite <- State. exists (Direct 136). split; [vm_compute; reflexivity|]. intros q n need Attempt.
    change (Some (131352,8,Write) = Some (q,n,need)) in Attempt. injection Attempt as <- <- <-.
    left. left. vm_compute. repeat split; discriminate.
  - intros v Delivery Run'. exists l. split; [apply rt_refl|exact (Next v (delivered u hs v Delivery) Run')].
Qed.

Theorem outside : task E r (fam_outside md).
Proof.
  intros x c l p u -> Path Kind Site Cut Reach Inv.
  destruct (OverrideArgument.outside _ _ _ Kind Site) as [-> Nonempty].
  destruct (argument E _ Path Nonempty) as (st & z & -> & Args).
  set (l := before st z) in *. change (tree false l 30 u).
  refine (walk 30 l u ltac:(simpl; tauto) eq_refl Reach _).
  intros a A. exists l. split; [apply rt_refl|]. refine (walk 31 l a ltac:(simpl; tauto) eq_refl A _).
  intros b B. exists l. split; [apply rt_refl|]. refine (walk 32 l b ltac:(simpl; tauto) eq_refl B _).
  intros d D. exists l. split; [apply rt_refl|]. refine (transfer l d D _).
  intros e Accept G. refine (walk 34 l e ltac:(simpl; tauto) eq_refl G _).
  intros g H. exists l. split; [apply rt_refl|]. refine (walk 35 l g ltac:(simpl; tauto) eq_refl H _).
  intros i I. exists l. split; [apply rt_refl|]. refine (walk 36 l i ltac:(simpl; tauto) eq_refl I _).
  intros v Run. exact (resume st z u v Inv Args Accept Run).
Qed.
End Image.
