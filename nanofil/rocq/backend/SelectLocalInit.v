(** Clearing a local on the stack must leave the rest of the function's
    data alone. We check each word against the saved registers, temporary
    values and other locals in the same [[frame]]. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Layout Emit Regs Amd64Word Amd64Asm Located LocatedAllocation
  SelectDriver SelectAuxSlot SelectMoves SelectReturn SelectLocalPrefix.
Import ListNotations.
Local Open Scope Z_scope.

Definition storage rc x :=
  match nm_find x (cx_locals (rc_cx rc)), slot (rc_cx rc) (KStackAux x) with
  | Some obj, Some root => Some (obj,root)
  | _, _ => None end.

Definition ranges obj root := [(ls_aux obj - 8 - 2 * ls_padded obj,ls_aux obj);(root-8,root)].

Definition separate left right := forallb (fun a => forallb (fun b =>
  (snd a <=? fst b) || (snd b <=? fst a)) right) left.

(** A pointer store saves the address of the heap object's shadow
    array in a scratch slot. A local must never occupy that slot. *)
Definition local_slot rc pm d := aux_slot rc pm d &&
  match slot (rc_cx rc) KAux with Some scratch => negb (d =? scratch) | None => true end.

Lemma local_slot_ok rc pm d s u : local_slot rc pm d = true -> exit_area rc s u ->
  slot_ok rc s u d /\ (forall n k, In (n,k) (pm_temps pm) -> ~ occupies pm n k (HSlot d)) /\
  slot (rc_cx rc) KAux <> Some d.
Proof.
  unfold local_slot. rewrite andb_true_iff. intros [Test Other] Area.
  destruct (aux_slot_ok _ _ _ _ _ Test Area) as [Good Free]. split; [exact Good|]. split; [exact Free|].
  intro Eq. rewrite Eq,Z.eqb_refl in Other. discriminate.
Qed.

Definition layout_ok f pl rc x size :=
  match storage rc x with
  | None => false
  | Some (obj,root) =>
      let p := ls_payload obj in let d := ls_aux obj in let pad := ls_padded obj in
      let n := pad / 8 in let free := local_slot rc (allocated_placement f pl rc) in
      (0 <=? size) && (size =? ls_size obj) && (size <=? pad) && (pad mod 8 =? 0) &&
      (d =? p + pad + 8) && immediate_fits S64 n &&
      separate [(p-pad,d)] [(root-8,root)] && free d && free root &&
      forallb (fun i => free (p - 8 * Z.of_nat i) && free (d - 8 - 8 * Z.of_nat i)) (seq 0 (Z.to_nat n)) &&
      forallb (fun other => name_eqb x (fst other) ||
        match storage rc (fst other) with
        | Some (o,r) => separate (ranges obj root) (ranges o r)
        | None => false end) (local_objects f)
  end.

Definition locals_ok f pl rc := once f &&
  forallb (fun xn => layout_ok f pl rc (fst xn) (snd xn)) (local_objects f).

Definition fam_local x := match action x with
  | Instruction O _ _ (EPlain _ (PAbi [AInitializeLocal _])) =>
      locals_ok (fn x) (lowered x) (context x)
  | _ => false end.

Lemma checked_slots f pl rc x size obj root s u :
  layout_ok f pl rc x size = true -> storage rc x = Some (obj,root) -> exit_area rc s u ->
  let p := ls_payload obj in let d := ls_aux obj in let n := ls_padded obj / 8 in
  slot_ok rc s u d /\ slot_ok rc s u root /\
  forall i, 0 <= i < n -> slot_ok rc s u (p - 8*i) /\ slot_ok rc s u (d-8-8*i).
Proof.
  intros Test Obj Area p d n. unfold layout_ok in Test. rewrite Obj in Test.
  rewrite !andb_true_iff in Test. destruct Test as [[[[_ D] R] Words] _].
  split; [exact (proj1 (local_slot_ok _ _ _ _ _ D Area))|].
  split; [exact (proj1 (local_slot_ok _ _ _ _ _ R Area))|].
  intros i Range. apply forallb_forall with (x:=Z.to_nat i) in Words.
  - rewrite Z2Nat.id in Words by lia. apply andb_true_iff in Words as [P A].
    split; [exact (proj1 (local_slot_ok _ _ _ _ _ P Area))|exact (proj1 (local_slot_ok _ _ _ _ _ A Area))].
  - apply in_seq. unfold n in Range. lia.
Qed.
