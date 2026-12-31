(** The linked machine can stop anywhere in the leaf. Before the
    private [[frame]] exists, the adapter uses the public call to
    justify its accesses. The body then uses the selected IR steps. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Plan Regs Amd64Flow Amd64File Amd64Word Amd64Machine Amd64Memory Amd64Step
  Amd64Procedure Amd64AuditCompiler Amd64Compiled Amd64LoopGuard Gimso SelectTerms SelectRuntime
  SelectCrossEdge FunctionImage SelectRouting SelectDriver PacketFixture PacketImage PacketHeap
  PacketPlacement PacketSpace PacketStates PacketSeed.
From Backend Require RootProvider RootKind PacketRoot ImagePolicy ImageSelection PacketAsk LeafServices
  PacketRuntime PacketLinks SelectFastCall SelectInv SelectVariadicSave SelectVariadicRoute.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import Amd64ProcedureLoop FileCuts ImagePoint.
From Backend Require LeafPlan LeafDriver RootProvider RootPacket PacketFacts BufferEntry LinkedIR ProviderDelivery.
Local Abbreviation views := (ImageViews.constant shared).
Local Abbreviation E := (LinkedIR.E_link PacketImage.lookup).
Local Abbreviation svc := (LeafServices.services dst).

Lemma frame D c : PacketRoot.Generic.ready (rebind shared D) other c ->
  exists fr, call_frame (call_function c) (call_arguments c) = Some fr.
Proof.
  intros R. destruct (PacketRoot.Generic.initial_call _ _ _ R) as
    ([Fn|[]] & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ & _ & _ & _ & _ & (([Len _] & _) & _ & Given & _) & _).
  injection Fn as Fn. destruct (PacketFacts.described _ _ _ _ _ _ Given) as [_ Canon].
  pose proof (Forall2_length Canon) as Size. rewrite length_map in Size.
  assert (Enough : (List.length (fn_params (call_function c)) <= List.length (call_arguments c))%nat) by lia.
  apply Nat.ltb_ge in Enough. unfold call_frame. rewrite Enough,<- Fn. eexists; reflexivity.
Qed.
Lemma cuts D c : RootPacket.packet D c -> exists inv, ImagePoint.cuts pair locate units relocate views PacketImage.lookup dst D c inv.
Proof.
  intros P. pose proof P as (b & ws & res & _ & Ready & _ & _ & _ & _ & _ & _ & Label & _).
  pose proof (PacketRoot.Generic.initial_call _ _ _ Ready) as (Member & Test & _).
  pose proof (LeafPlan.select_leaf E D c Test P) as Choice.
  destruct (RootProvider.handoff _ _ _ _ _ _ _ _ _ _ _ Choice) as (cut & rep & Again & Cursor).
  set (inv := LeafDriver.cursor pair locate units relocate views PacketImage.lookup dst D linked svc c).
  assert (Start : inv q (call_machine c)) by exact (LeafDriver.enter pair locate units relocate views PacketImage.lookup dst D linked svc c cut rep q _ Again Cursor).
  pose proof (LeafDriver.stays_here pair locate units relocate views PacketImage.lookup dst D linked svc c) as Stay.
  exists inv. split; [intros p u l n j t _ _ _ Bad; exact (False_rect _ (no_override _ _ _ _ Bad))|].
  split; [intros p u l a j t [Active _] At _ Away; now rewrite (Stay _ _ _ Active At) in Away|].
  split; [intros p u l n j t [Active _] At _ _ Away; now rewrite (Stay _ _ _ Active At) in Away|].
  split; [|intros p u l j t [Active _] At Away; now rewrite (Stay _ _ _ Active At) in Away].
  split.
  { intros p Eq. change (label_pc right_code (call_label c) = Some p) in Eq.
    change (label_pc right_code (call_label c) = Some q) in Label.
    rewrite Label in Eq. now injection Eq as <-. }
  intros p u [Active _].
  destruct (LeafDriver.audit pair locate units relocate views PacketImage.lookup dst D linked svc c p u (build dst) Member (frame D c Ready) Active) as (Rec & Progress & ir & Path & Safe).
  split; [exact Rec|]. split; [exact Progress|]. split.
  { exists ir. split; [exact Path|]. intros acc Attempt. specialize (Safe acc Attempt).
    assert (Same : BufferEntry.buffer c = PacketRoot.adapter c).
    { unfold BufferEntry.buffer,PacketRoot.adapter. destruct Member as [Eq|[]]. injection Eq as <-. reflexivity. }
    unfold owns,BufferEntry.owned in Safe. rewrite Same in Safe. exact Safe. }
  split; [intros; eapply LeafDriver.label; eassumption|].
  intros op suf args h l At Away run.
  pose proof (fun act v => LeafDriver.inside pair locate units relocate views PacketImage.lookup dst D linked svc c p u op suf args h act v Active At Away) as Step.
  split; [intros j v Next; exact (Step (Go j) v Next)|].
  intros k v Done. destruct (Step (Halt (Procedure (Returned k))) v Done) as (o & m & Report & Paid).
  split; [|now exists o,m]. unfold PacketRoot.result in Report. rewrite Test in Report.
  destruct Report as [(fr & fuel & last & K & ro & arrays & _ & _ & _ & _ & _ & _ & _ & _ & Pc & _) _]. exact Pc.
Qed.
