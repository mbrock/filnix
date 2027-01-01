(** A pointer store saves the address of the [[aux]] array across a
    call to the collector. The scratch slot must miss both words of
    every pointer, including the operands that the store reloads. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Machine Located
  SelectRep SelectInstall SelectMoves SelectReturn SelectHomes.
Local Open Scope Z_scope.

Definition aux_slot rc pm d := spare rc d && forallb (fun nk =>
  negb (same_home (HSlot d) (pm_home pm (fst nk))) &&
  match snd nk with P => negb (same_home (HSlot d) (pm_lower pm (fst nk))) | _ => true end)
  (pm_temps pm).

Lemma aux_slot_ok rc pm d s u : aux_slot rc pm d = true -> exit_area rc s u ->
  slot_ok rc s u d /\ forall n k, In (n,k) (pm_temps pm) -> ~ occupies pm n k (HSlot d).
Proof.
  unfold aux_slot. rewrite andb_true_iff,forallb_forall. intros [Test Free] Area. split.
  2: { intros n k Member. specialize (Free (n,k) Member). cbn [fst snd] in Free.
    rewrite andb_true_iff in Free. intros [Home|[-> Home]]; rewrite <- Home in Free;
      cbn [same_home] in Free; rewrite Z.eqb_refl in Free; intuition discriminate. }
  unfold spare,slot_test,apart in Test. destruct (slot _ _) as [q|] eqn:Slot; [|now rewrite !andb_false_r in Test].
  rewrite !andb_true_iff,!orb_true_iff,andb_true_iff,!orb_true_iff,negb_true_iff,!Z.leb_le,Z.eqb_eq in Test.
  destruct Test as [[[[[[[D Hi] Align] Fits] Thread] BufferSlot] Saves] Link].
  destruct Area as [_ Low Limit _ Sep _ Map _ _]. unfold at_slot in *. constructor; try assumption; try lia.
  - unfold at_slot. lia.
  - unfold at_slot. lia.
  - apply Map. unfold at_slot. left. lia.
  - intros p x Saved. unfold saved in Saved. rewrite Slot in Saved. unfold at_slot in *.
    destruct Saved as [[-> _]|[[-> _]|[(a & Eq & -> & _)|[(r & a & InS & -> & _)|[(a & Eq & _ & -> & _)|Last]]]]]; try lia.
    + injection Eq as <-. lia.
    + apply forallb_forall with (x:=(r,a)) in Saves; [|assumption]. cbn [snd] in Saves.
      rewrite orb_true_iff,!Z.leb_le in Saves. lia.
    + rewrite Eq,orb_true_iff,!Z.leb_le in BufferSlot. lia.
    + destruct (rc_framed rc); [destruct Last as [[-> _]|[-> _]]|destruct Last as [-> _]]; intuition discriminate || lia.
  - intros F. rewrite F in Link. unfold frame_link,at_slot. intuition discriminate || lia.
Qed.
