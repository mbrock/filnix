(** The packet sender passes nine pointers to a function with four
    named parameters. Its adapter calls a private [[frame]] after the
    promotion helper copies the arguments. We check the emitted code
    and the public caller's obligations together. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Plan Regs Amd64Flow Amd64File Amd64Word Amd64Machine Amd64Memory Amd64Step
  Amd64Procedure Amd64AuditCompiler Amd64Compiled Amd64LoopGuard Gimso SelectTerms SelectRuntime
  SelectCrossEdge FunctionImage SelectRouting SelectDriver PacketFixture PacketImage PacketHeap
  PacketPlacement PacketSpace PacketStates PacketSeed.
From Backend Require RootProvider RootKind PacketRoot ImagePolicy ImageSelection PacketAsk LeafServices
  PacketRuntime PacketLinks SelectFastCall SelectInv SelectVariadicSave SelectVariadicRoute.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import RootPacket SelectLayout SelectLetRoute SelectCursorForm Located SelectCopy.
From Backend Require RootPaths RootWindow RootSnapshot RootProvider RootLeave RootCut RootPosition RootReturn ProviderDelivery BufferEntry.
From Backend Require Import Fuse SelectWindows.
Definition snap := Eval vm_compute in nth 1 (items other) item0.
Definition ret := Eval vm_compute in nth 2 (items other) item0.
Lemma last_point b xs j pc :
  matches pieces other ret (Exec b xs j) pc -> pc = SelectDriver.start pieces ret /\ xs = [] /\ j = JRetVoid.
Proof.
  intro Match. unfold matches in Match. let v := eval vm_compute in (action ret) in change (action ret) with v in Match.
  destruct Match as (Pc & block0 & pre & post & B0 & E0 & Aligned & Prefix & Empty & Point).
  injection Point as Label Code Jump.
  destruct Aligned as (_ & _ & Source & _ & _ & End & Groups).
  rewrite flat_map_app,<- app_assoc in Source.
  apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
  unfold ending in End. destruct End as [_ Tail].
  assert (Erased : prepared_insts (flat_map source post ++ residual block0 (pre ++ post)) = []).
  { unfold prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity. }
  split; [exact Pc|]. rewrite Code,Jump. injection B0 as <-. split; [|reflexivity].
  destruct (flat_map source pre) as [|a t].
  - cbn [app] in Source. rewrite <- Source in Erased. discriminate.
  - injection Source as _ Rest. symmetry in Rest. now apply app_eq_nil in Rest as [_ Rest].
Qed.

From Backend Require LeafDriver.
Definition mode D := LeafDriver.mode PacketImage.pair PacketImage.locate units relocate (ImageViews.constant shared)
  PacketImage.lookup dst D linked (LeafServices.services dst).
Lemma stay D : stays_on (mode D) (SelectDriver.emitted ret).
Proof.
  let ls := eval vm_compute in (SelectDriver.emitted ret) in change (stays_on (mode D) ls).
  repeat (apply ins_stays; [discriminate|]). intros ? [].
Qed.
Lemma placed : placed_at (output_lines pieces) (SelectDriver.start pieces ret) (SelectDriver.emitted ret).
Proof.
  let ls := eval vm_compute in (SelectDriver.emitted ret) in
    exact (placed_in_piece (firstn 34 right_code) ls (skipn (34 + List.length ls) right_code)).
Qed.
Theorem select_leaf E D c (test : PacketRoot.adapter c = true) :
  packet D c -> RootProvider.selected E (rebind shared D) other (rt B) leaf_env c test q right_code target (mode D).
Proof.
  intros (first0 & ws & res & _ & Ready).
  pose proof Ready as (_ & _ & _ & Honest & _ & Built & _ & _ & _ & _ & _ & _ & Fn & _).
  set (rep := RootPaths.restrict (RootPosition.body E (rebind shared D) other pieces target leaf_env c test false (support D) [])).
  refine (RootProvider.select E _ _ _ _ c test q pieces target (mode D) false (support D) item0 first0 [] image0 ws res 41472 (fun x => locate x = None) rep Ready _ _).
  - intros l p v State Body. exists l. split; [apply rt_refl|exact (conj State Body)].
  - intros l pc u Reach (State & _ & [x Site] & Cut).
    pose proof State as [Callers Exec0]. destruct l as [[f st0 locals doom pt] cs mem fuel].
    cbn [lc_callers lc_frame lf_at] in Callers,Exec0. subst cs. destruct pt as [| |b xs j]; try contradiction.
    pose proof Cut as (inside & [Now|[_ (x0 & b0 & bs & st1 & z & base & resume & im & Bad & _)]] & Path & Account); [|discriminate].
    pose proof (RootCut.body _ _ _ _ _ _ _ _ _ _ _ _ _ Now test eq_refl) as (Clean & Empty & _).
    pose proof Site as (X & Name & _ & Match). cbn [lc_frame lf_fn lf_doomed lf_at lf_locals] in Name,Clean,Empty,Match.
    subst f doom. change (In x [item0;snap;ret]) in X. destruct X as [<-|[<-|[<-|[]]]].
    + contradiction.
    + exact (RootSnapshot.snapshot_run_by (rebind shared D) other pieces target leaf_env (mode D) c inside test (support D) snap _ _ _ Honest Built eq_refl Site State Now Path Account).
    + destruct (last_point _ _ _ _ Match) as (-> & -> & ->). specialize (Empty eq_refl). subst locals.
      exact (RootLeave.leave E (rebind shared D) other pieces _ target (mode D) leaf_env rep c ret st0 b JRetVoid mem fuel u false (support D) test
        Built (proj1 Site) Fn I eq_refl placed (stay D) Cut).
Qed.
