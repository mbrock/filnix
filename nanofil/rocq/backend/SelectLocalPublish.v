(** The machine clears a local before it tells the collector where to
    find its pointers. We show that writing the address and length of
    the [[aux]] array leaves those bytes at zero. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Asm
  Amd64File Located Gimso SelectRep SelectMoves SelectFragment SelectReturn SelectSpill
  SelectLocalState SelectLocalFrame SelectLocalZero SelectLocalInit.
Local Open Scope Z_scope.

Lemma install space rc s u t v m x size base obj root :
  let p := ls_payload obj in let d := ls_aux obj in let pad := ls_padded obj in let n := pad / 8 in
  fst space <= base < snd space -> base + size <= snd space -> fresh m (local_req size) base ->
  Runtime.freed_empty (m_regions m) ->
  storage rc x = Some (obj,root) -> ls_size obj = size -> 0 <= size <= pad -> pad mod 8 = 0 ->
  d = p + pad + 8 -> (d <= root-8 \/ root <= p-pad) -> immediate_fits S64 n = true ->
  slot_ok rc s u d -> cleared s u t p n -> cleared s t v (d-8) n ->
  installed space rc s (published s v d root n) (allocated m (local_req size) base) x size (new_id m base) /\
  forall i, 0 <= i < pad -> bytes (published s v d root n) (at_slot s d+8+i) mod 256 = 0.
Proof.
  intros p d pad n Lo Hi Fresh Empty Storage Size Fits Align D Apart Fit Slot [_ [Payload _]] [_ [Aux Keep]].
  unfold storage in Storage. destruct (nm_find _ _) as [o|] eqn:Obj; [|discriminate].
  destruct (slot _ _) as [r|] eqn:Root; [|discriminate]. injection Storage as -> ->.
  assert (Width : pad = 8*n) by (unfold n; pose proof (Z.div_mod pad 8 ltac:(lia)); lia).
  assert (Address : wrap S64 (at_slot s d) = at_slot s d).
  { apply wrap_small. split; [exact (slot_low _ _ _ _ Slot)|].
    pose proof (slot_range _ _ _ _ Slot). pose proof (get_reg_range S64 RSP s).
    unfold at_slot,stack. lia. }
  assert (Count : wrap S64 n = n).
  { apply wrap_small. apply fits_signed_iff in Fit. change (-2147483648 <= n < 2147483648) in Fit.
    change (0 <= n < 18446744073709551616). lia. }
  assert (Unchanged : forall a, at_slot s d + 8 <= a < at_slot s p + pad ->
    bytes (published s v d root n) a = bytes v a).
  { intros a Range. cbn [published set_bytes set_reg bytes]. unfold at_slot in *.
    unfold write_at. rewrite !write_bytes_outside by (change (Z.of_nat (size_bytes S64)) with 8; lia). reflexivity. }
  split.
  2: { intros i Range. rewrite Unchanged,Aux; [reflexivity| |]; unfold at_slot in *; lia. }
  split; [exact Lo|]. split; [exact Hi|]. split; [exact (proj1 (proj2 Fresh))|].
  split; [cbn [allocated m_regions object_region r_id]; now rewrite Values.oid_eqb_refl|]. split.
  - intros i Range. apply new_byte; [exact Empty|exact Fresh|change (base <= base+i < base+size); lia].
  - exists obj,root. split; [exact Obj|]. split; [exact Size|]. split; [exact Root|].
    split; [unfold contents; cbn [published set_bytes set_reg bytes]; now rewrite read_write_at_same|].
    split.
    + unfold contents. cbn [published set_bytes set_reg bytes]. fold d n.
      rewrite read_write_at_apart,read_write_at_same; [exact Count|]. unfold at_slot. change (Z.of_nat (size_bytes S64)) with 8. lia.
    + intros i Range. fold p. cbn [allocated m_bytes local_req req_extent new_id Values.addr].
      rewrite (proj2 (Z.leb_le base (base+i)) ltac:(lia)), (proj2 (Z.ltb_lt (base+i) (base+size)) ltac:(lia)).
      rewrite Unchanged,Keep,Payload; [reflexivity| | |]; unfold at_slot in *; lia.
Qed.

Lemma initialize_checked {rt code} (a : addresses rt code) c lo l f pl rc b index s u space base x size
    (post : machine -> Prop) :
  within c s -> exit_area rc s u -> get_reg S64 RBP u = stack s - 8 ->
  layout_ok f pl rc x size = true -> fst space <= base < snd space -> base + size <= snd space ->
  fresh (lc_mem l) (local_req size) base -> Runtime.freed_empty (m_regions (lc_mem l)) ->
  (forall obj root t v, let n := ls_padded obj / 8 in
    storage rc x = Some (obj,root) -> cleared s u t (ls_payload obj) n -> cleared s t v (ls_aux obj-8) n ->
    let last := published s v (ls_aux obj) root n in
    installed space rc s last (allocated (lc_mem l) (local_req size) base) x size (new_id (lc_mem l) base) /\
    (forall i, 0 <= i < ls_padded obj -> bytes last (at_slot s (ls_aux obj)+8+i) mod 256 = 0) -> post last) ->
  trace a c lo l (raction_lines rc b index (AInitializeLocal x)) u post.
Proof.
  intros Bounds Area BP Test Lo Hi Fresh Empty Done. pose proof Test as Check. unfold layout_ok in Check.
  destruct (storage rc x) as [[obj root]|] eqn:Storage; [|discriminate].
  destruct (checked_slots _ _ _ _ _ _ _ _ _ Test Storage Area) as (D & R & Slots).
  rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Check.
  destruct Check as [[[[[[[[[[Pos Size] Fit] Align] Order] Count] Apart] _] _] _] _].
  cbn [separate forallb fst snd] in Apart. rewrite !andb_true_r,orb_true_iff,!Z.leb_le in Apart.
  assert (Found : nm_find x (cx_locals (rc_cx rc)) = Some obj /\ slot (rc_cx rc) (KStackAux x) = Some root).
  { unfold storage in Storage. destruct (nm_find _ _), (slot _ _); try discriminate. now injection Storage as -> ->. }
  eapply initialize with (obj:=obj) (root:=root) (rc:=rc) (s:=s);
    [exact Bounds|exact (proj1 Found)|exact (proj2 Found)|exact BP|apply Z.div_pos; lia|exact Count|exact D|exact R|exact Slots|].
  intros t v A B. apply (Done obj root t v eq_refl A B). eapply install with (u:=u) (t:=t); eauto; lia.
Qed.

(** The compiler gives an empty local a root slot and an array length
    of zero. Its base can be the first address of the arena, but it
    cannot be the address just past the end. *)
From Stdlib Require Import String.
From Nanofil Require Import IRNotation.
Import ListNotations.

Example zero_size : let f := ir_fn{ "export" "empty"() -> (RClass L) {
    @"start": alloca "cell" 0 => ret #0
  } } in
  let sy := Abi.module_symbols [IFunc f] in
  let s := mkMachine (fun _ => 128) (fun _ => false) (fun _ => 0) (fun _ => true) in
  let m := allocated (mkMem (fun _ => 0) [] (fun _ => Values.CNone) (fun _ => None)) (local_req 0) 16 in
  let v := published s s 24 32 0 in
  exists pl rc, Abi.lower_function sy f = Some pl /\
    Amd64StaticUsesLines.allocated_context sy f pl = Some rc /\
    installed (16,32) rc s v m (TAtom "cell") 0 (Values.global_id 16) /\
    ~ installed (0,16) rc s v m (TAtom "cell") 0 (Values.global_id 16).
Proof.
  intros f sy s m v. eexists. eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split.
  - split; [cbn; lia|]. split; [cbn; lia|]. split; [reflexivity|]. split; [reflexivity|].
    split; [intros; lia|]. eexists. eexists. split; [vm_compute; reflexivity|]. split; [reflexivity|].
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros i I; cbn in I; lia.
  - intros [Bound _]. cbn in Bound. lia.
Qed.
