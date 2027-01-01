(** A linked frame records the old top and the function's origin
    before publishing its address. The stores touch neither the saved
    words nor the roots that the prologue has just cleared. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Word Amd64Frame
  Amd64Machine Amd64Step Amd64Flow Amd64AuditDecode Amd64AllocatedHome
  Amd64Survives Amd64StaticUsesLines Amd64AuditInterface Amd64EmitFrame Amd64EmitStack
  Amd64EmitListing Amd64Labels SelectRep SelectInstall SelectHomes SelectImagePrefix SelectImageMoves.
From Backend Require Amd64EmitHeader RegsProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition header rc := let cx := rc_cx rc in let base := cx_base cx in
  if rc_framed rc then
    [ins "mov" "q" [mem thread_top_frame "rdi"; reg "rax"];
     ins "mov" "q" [reg "rax"; mem (-base) "rbp"]] ++ origin_store cx "c" ++
    [ins "lea" "q" [mem (-base) "rbp"; reg "rax"];
     ins "mov" "q" [reg "rax"; mem thread_top_frame "rdi"]]
  else [].

Definition publish rc im := let cx := rc_cx rc in let base := cx_base cx in
  if rc_framed rc then
    let a := Address base in let o := Origin (origin_label (cx_name cx) "c") in
    let parent := put_slot (put_reg im RAX (link im)) base (link im) in
    let tagged := put_slot (put_reg parent RAX o) (base-8) o in
    put_link (put_reg tagged RAX a) a
  else im.

Section Frame.
Context (rc : rctx) (count : Z).
Hypothesis Ready : frame_ready rc count.

Lemma fields : (16 <=? cx_base (rc_cx rc)) = true /\ slot_test rc (cx_base (rc_cx rc)) = true /\
  slot_test rc (cx_base (rc_cx rc)-8) = true.
Proof.
  pose proof (base_bounds _ _ Ready). pose proof (base_aligned _ _ Ready) as Align.
  unfold slot_test,depth. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq.
  repeat split; try lia. apply Z.mod_divide in Align as [i I]; [|lia].
  apply Z.mod_divide; [lia|]. exists (i-1). lia.
Qed.

Lemma install f pl im : frame_encodable (rc_cx rc) ->
  compute rc f (symbolic_labels (allocated_tail f pl rc)) im (header rc) = Some (publish rc im).
Proof.
  intro Fits. unfold header,publish. destruct (rc_framed rc); [|reflexivity].
  set (b := cx_base (rc_cx rc)). set (o := origin_label (cx_name (rc_cx rc)) "c").
  assert (Label : existsb (String.eqb o) (symbolic_labels (allocated_tail f pl rc)) = true).
  { apply existsb_exists. exists o. split; [|apply String.eqb_refl].
    unfold allocated_tail,origins. cbn zeta. rewrite !symbolic_labels_app.
    do 7 (apply in_or_app; right). apply in_or_app. left. apply in_or_app. right.
    apply in_or_app. left. right. now left. }
  destruct fields as [_ [Base Orig]]. fold b in Base,Orig.
  assert (Both : fits_signed S32 (-b) = true /\ fits_signed S32 (-(b-8)) = true).
  { pose proof (base_bounds _ _ Ready). unfold frame_encodable in Fits. rewrite !fits_signed_iff.
    change (size_modulus S32 / 2) with 2147483648. unfold b. lia. }
  assert (Store : forall d mid, fits_signed S32 (-d) = true -> slot_test rc d = true ->
    transfer rc f (symbolic_labels (allocated_tail f pl rc)) mid (ins "mov" "q" [reg "rax";mem (-d) "rbp"]) =
      Some (put_slot mid d (registers mid RAX))).
  { intros d mid Fit Test. pose proof (decode_stack_store d "rax" RAX Fit eq_refl) as D.
    unfold ins in D |- *. cbn [transfer]. rewrite D. cbn [move store_source]. now rewrite Z.opp_involutive,Test. }
  assert (Rip : forall mid, transfer rc f (symbolic_labels (allocated_tail f pl rc)) mid
    (ins "lea" "q" [rip o;reg "rax"]) = Some (put_reg mid RAX (Origin o))).
  { intro mid. pose proof (Amd64EmitHeader.decode_origin o "rax" RAX eq_refl) as D.
    unfold ins in D |- *. cbn [transfer]. now rewrite D,Label. }
  assert (Addr : forall mid, transfer rc f (symbolic_labels (allocated_tail f pl rc)) mid
    (ins "lea" "q" [mem (-b) "rbp";reg "rax"]) = Some (put_reg mid RAX (Address b))).
  { intro mid. pose proof (Amd64EmitHeader.decode_frame_address b "rax" RAX (proj1 Both) eq_refl) as D.
    unfold ins in D |- *. cbn [transfer]. now rewrite D,Z.opp_involutive. }
  assert (Read : transfer rc f (symbolic_labels (allocated_tail f pl rc)) im
    (ins "mov" "q" [mem thread_top_frame "rdi";reg "rax"]) = Some (put_reg im RAX (link im))) by reflexivity.
  unfold origin_store. fold b o. replace (eight - b) with (-(b-8)) by (unfold eight; lia).
  cbn [app compute]. rewrite Read,(Store b _ (proj1 Both) Base),Rip,(Store _ _ (proj2 Both) Orig),Addr.
  reflexivity.
Qed.

(** The private arguments arrive before the link changes. The other
    arguments arrive after it changes. Both groups respect the same
    boundary between temporary slots and the caller's saved words. *)
Lemma protected f rs mid out : cx_name (rc_cx rc) = name_text (fn_name f) -> untouched rs ->
  intact rc (installed rc rs) mid -> intact rc (publish rc mid) out ->
  saved_image rc out = true /\ origin_image f rc out = true.
Proof.
  intros Name U [L [S R]] [L' [S' R']]. destruct (unchanged rc rs) as [Regs Top].
  rewrite Top in L. pose proof (base_bounds _ _ Ready) as Bounds.
  assert (Earlier : forall d, d <= cx_base (rc_cx rc)-16 -> ~ temporary_slot rc d ->
    slots out d = slots (installed rc rs) d).
  { intros d B N. rewrite S' by exact N. unfold publish. destruct (rc_framed rc); [|now apply S].
    cbn [slots put_link put_reg put_slot]. rewrite (proj2 (Z.eqb_neq d (cx_base (rc_cx rc)-8)) ltac:(lia)),
      (proj2 (Z.eqb_neq d (cx_base (rc_cx rc))) ltac:(lia)). now apply S. }
  assert (Old : forall d, d <= 0 -> slots out d = slots (start_image rs) d).
  { intros d D. rewrite Earlier; [exact (caller _ _ Ready _ _ D)|lia|]. intros [[B _] _]. lia. }
  assert (Save : forall d r, frame_word (rc_cx rc) d -> ~ temporary_slot rc d ->
    slots (installed rc rs) d = Original r -> saved_slot rc out d r = true).
  { intros d r [B A] N E. unfold saved_slot,slot_test,depth. rewrite Earlier by assumption || lia.
    rewrite E. cbn [same_source]. rewrite gpr_eqb_refl,!andb_true_iff,!Z.leb_le,Z.eqb_eq,!orb_true_iff. intuition lia. }
  assert (Thread : saved_slot rc out (thread_offset rc) RDI = true).
  { apply Save; [exact (word_bounds _ _ Ready _ _ (thread_at _ _ Ready))|intros [_ [N _]]; now apply N|].
    unfold installed. cbn [slots put_slot]. now rewrite Z.eqb_refl. }
  assert (Saves : forallb (fun rd => saved_slot rc out (snd rd) (home_register (fst rd))) (rc_saves rc) = true).
  { apply forallb_forall. intros [h d] I. apply Save; [exact (proj1 (save_bounds _ _ Ready _ _ I))| |exact (saved _ _ Ready _ _ _ I)].
    intros [_ [_ N]]. exact (N h I). }
  assert (Others : forallb (fun r => existsb (fun rd => hreg_eqb r (fst rd)) (rc_saves rc) ||
    same_source (registers out (home_register r)) (Original (home_register r))) callee_saved_hregs = true).
  { apply forallb_forall. intros h I. destruct (existsb _ _) eqn:E; [reflexivity|].
    assert (H : hreg_callee_saved h = true) by (destruct h; cbn [callee_saved_hregs In] in I; intuition discriminate).
    assert (N : ~ saved_register rc h).
    { unfold saved_register. intros InH%in_map_iff. destruct InH as (rd & <- & InH).
      apply Bool.diff_true_false. rewrite <- E. symmetry. apply existsb_exists. exists rd. split; [exact InH|apply RegsProof.hreg_eqb_refl]. }
    rewrite R' by assumption. assert (Eq : registers (publish rc mid) (home_register h) = registers mid (home_register h))
      by (unfold publish; destruct (rc_framed rc),h; reflexivity).
    rewrite Eq,R,Regs,U by assumption. cbn [same_source]. now rewrite gpr_eqb_refl. }
  unfold saved_image,origin_image. rewrite (Old (-8) ltac:(lia)),(Old 0 ltac:(lia)),(thread_at _ _ Ready),Thread,Saves,Others,L'.
  unfold publish in S' |- *. destruct (rc_framed rc); [|now rewrite L].
  destruct fields as [Lo [Base Orig]]. rewrite Lo,Base,Orig.
  rewrite S' by (intros [[B _] _]; lia). rewrite S' by (intros [[B _] _]; lia).
  cbn [slots link put_link put_slot put_reg same_source].
  rewrite (proj2 (Z.eqb_neq (cx_base (rc_cx rc)) (cx_base (rc_cx rc)-8)) ltac:(lia)),!Z.eqb_refl,L,Name.
  cbn [same_source]. now rewrite !String.eqb_refl.
Qed.
End Frame.
