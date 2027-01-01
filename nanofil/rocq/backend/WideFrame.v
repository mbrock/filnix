(** In the wide-return control the private caller reuses an argument
    slot for the result. We check the slot against every saved word and
    reconstruct the active [[frame]] after the store. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Maps Identity.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Gimso SelectTerms SelectRep SelectRuntime Amd64Compiled Amd64AuditCompiler
  Located LocatedAllocation SelectDriver SelectStack SelectReturn SelectInv SelectLiveness PacketBodyCut
  SelectFootprint SelectRouting Amd64Published Amd64Step SelectFragment OpenLocated Amd64NativeHeap SelectRetained SelectHeap.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import WideFixture WideHeap WidePost SelectMoves.
From Backend Require RootCut.
Section Frame.
Variable flags0 : flag -> bool.
Let v := after flags0.
Lemma saved_at p x : saved rc b p x ->
  read_at S64 (bytes v) p = x /\ (p=132392 \/ p=132384 \/ p=132360 \/ p=132320 \/ p=144).
Proof.
  intros [[-> ->]|[[-> ->]|[(d & D & -> & ->)|[(r & d & Bad & _)|[(d & Buffer & _)|Link]]]]].
  - split;[vm_compute;reflexivity|left;vm_compute;reflexivity].
  - split;[vm_compute;reflexivity|right;left;vm_compute;reflexivity].
  - change (Some 24 = Some d) in D. injection D as <-. split;[vm_compute;reflexivity|right;right;left;vm_compute;reflexivity].
  - vm_compute in Bad. contradiction.
  - discriminate Buffer.
  - vm_compute in Link.
    destruct Link as [[-> ->]|[-> ->]];split;[vm_compute;reflexivity|tauto|vm_compute;reflexivity|tauto].
Qed.
Lemma actual_frame : SelectRep.frame rc b v.
Proof.
  do 2 (split;[vm_compute;reflexivity|]). split;[exists 24;reflexivity|].
  split;[intros r [<-|[<-|[<-|[<-|[<-|[]]]]]] _;vm_compute;reflexivity|].
  intros p x H. exact (proj1 (saved_at p x H)).
Qed.
Lemma actual_slot d : d=8 \/ d=16 \/ d=40 \/ d=48 -> slot_ok rc b v d.
Proof.
  intros [->|[->|[->| ->]]]; constructor;try solve [match goal with |- forall p x, saved _ _ _ _ -> _ => fail 1 | _ => vm_compute;intuition congruence end].
  all: intros p x H; destruct (proj2 (saved_at p x H)) as [->|[->|[->|[->| ->]]]];vm_compute;intuition congruence.
Qed.
Lemma actual_area : exit_area rc b v.
Proof.
  constructor; [ | | | |left| |intros p _|intros r d Bad;contradiction|];try (vm_compute;easy).
  intros _. split; [vm_compute;easy|]. exists 24. vm_compute;easy.
Qed.
Ltac cases H := let ts := eval vm_compute in (pm_temps pm) in
  match type of H with In ?p _ => change (In p ts) in H end;
  destruct H as [H|[H|[H|[H|[H|[]]]]]]; injection H as <- <-.
Lemma actual_homes : homes pm rc b temps v.
Proof.
  intros n k h H. cases H.
  all: intros [E|[P0 E]];try discriminate P0;subst h.
  all: vm_compute;intuition congruence.
Qed.
Lemma offsets n k d : In (n,k) (pm_temps pm) -> occupies pm n k (HSlot d) -> d=8 \/ d=16 \/ d=40 \/ d=48.
Proof.
  intros H O. cases H.
  all: destruct O as [E|[P E]];try discriminate P;vm_compute in E;try discriminate E.
  all: injection E as ->;auto.
Qed.
Lemma active : active_frame Wd md parts place inner b l v.
Proof.
  constructor.
  - exists (lowered first),rc. split;[reflexivity|]. split;[reflexivity|]. constructor;[exact actual_homes|exact actual_frame].
  - intros (f & block & g & d & ar & _ & _ & [Eq|[Eq|[]]] & Bad & _); injection Eq as <-; exfalso; apply Bad; reflexivity.
  - intros pl r P0 C. change (Some (lowered first) = Some pl) in P0. injection P0 as <-.
    change (Some rc = Some r) in C. injection C as <-. exact actual_area.
  - intros pl r n k d f placement P0 C H O. change (Some (lowered first) = Some pl) in P0. injection P0 as <-.
    change (Some rc = Some r) in C. injection C as <-. change (In (n,k) (pm_temps pm)) in H.
    change (occupies pm n k (HSlot d)) in O. exact (actual_slot d (offsets n k d H O)).
  - exists []. split;constructor.
  - intros p o H. exfalso. assert (T : top_link b b = 0) by (vm_compute;reflexivity).
    cbv zeta in H. rewrite T in H. induction H;[contradiction|assumption].
  - exact (eq_refl b).
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - intros pl r f P0 C. change (Some (lowered first) = Some pl) in P0. injection P0 as <-.
    change (Some rc = Some r) in C. injection C as <-. intros _. exists "c"%string. split;[right;now left|vm_compute;reflexivity].
Qed.
(** The store changes only private stack bytes. The public call still
    accounts for the heap roots that [WidePost.roots] checked. *)
Theorem post : RootCut.wide_post Wd md parts place c inner l u v.
Proof.
  split;[intros x _;reflexivity|]. split;[|split;[apply roots|intro Bad;contradiction Bad; reflexivity]].
  exists b. split;[exact active|]. intros x H.
  change (write_at S64 (bytes u) (at_slot b 8) 4294967313 x = bytes u x).
  unfold write_at. apply write_bytes_outside.
  assert (A : limit b - stack_slack = 98304) by (vm_compute;reflexivity).
  assert (B : stack b = 132392) by (vm_compute;reflexivity).
  assert (C : top_link b u = 132320) by (vm_compute;reflexivity).
  rewrite A,B,C in H. unfold at_slot. rewrite B. cbn. lia.
Qed.
End Frame.
