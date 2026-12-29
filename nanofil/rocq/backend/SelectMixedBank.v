(** The caller and the thunk fill the argument registers in the same
    order. Each move must leave earlier arguments in place. For an
    XMM destination the move may also overwrite RAX. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect Amd64Xmm Amd64File
  Amd64AllocatedHome Amd64StaticUsesLines Amd64AuditTransfer Located Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectPacket SelectStack SelectSpill SelectMixed SelectMixedWire SelectMixedLoad.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition xmm_number r := match r with
  | XMM0 => 0 | XMM1 => 1 | XMM2 => 2 | XMM3 => 3 | XMM4 => 4
  | XMM5 => 5 | XMM6 => 6 | XMM7 => 7 | _ => 8 end.

Lemma xmm_name i : 0 <= i < 8 -> exists r, xmm_register (xmm_reg i) = Some r /\ xmm_number r = i.
Proof.
  intro Range. assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
  repeat destruct H as [H|H]; subst i; eexists; now split.
Qed.

Definition stores v t ls := bytes t = bytes v /\ mapped t = mapped v /\
  kept_regs v t (RAX :: map snd bank) /\
  (forall name r, In (name,r) bank -> ~ In (LocReg name) ls -> get_reg S64 r t = get_reg S64 r v) /\
  forall i r, 0 <= i < 8 -> xmm_register (xmm_reg i) = Some r -> ~ In (LocXmm (xmm_reg i)) ls ->
    xmm_bits t r = xmm_bits v r.

Lemma stores_more v t u loc ls : stores v t [loc] -> stores t u ls -> stores v u (loc::ls).
Proof.
  intros (B & M & G & R & X) (B' & M' & G' & R' & X').
  split; [congruence|]. split; [congruence|]. split; [intros r Ne; now rewrite G',G by assumption|].
  split.
  - intros name r Lane Away. rewrite (R' name r Lane),(R name r Lane); cbn in *; tauto.
  - intros i r I E Away. rewrite (X' i r I E),(X i r I E); cbn [In] in *; tauto.
Qed.

Lemma carries_more v t ls base w loc z : stores v t ls -> ~ In loc ls ->
  permitted_lane (word_class w) loc -> carried v base (w,loc) z -> carried t base (w,loc) z.
Proof.
  intros (B & M & G & R & X) Away Lane Word. destruct loc as [name|x|i]; cbn [carried fst snd] in *.
  - destruct Word as (r & Slot & Value). exists r. split; [exact Slot|now rewrite (R _ _ Slot Away)].
  - destruct Lane as (_ & i & I & ->). destruct Word as (r & E & Value).
    exists r. split; [exact E|now rewrite (X _ _ I E Away)].
  - now rewrite B.
Qed.

Lemma stores_reg v name r z : In (name,r) bank -> stores v (set_reg S64 r z v) [LocReg name].
Proof.
  intro Lane. split; [reflexivity|]. split; [reflexivity|]. split.
  - intros q Away. apply get_set_reg_other. intro Eq. apply Away. right. subst q. exact (in_map snd bank (name,r) Lane).
  - split; [|reflexivity]. intros n q Q Away. apply get_set_reg_other. intros ->. apply Away. left.
    destruct Lane as [E|[E|[E|[E|[]]]]]; destruct Q as [F|[F|[F|[F|[]]]]]; congruence.
Qed.

Lemma stores_rax v t i r z : 0 <= i < 8 -> xmm_register (xmm_reg i) = Some r ->
  bytes t = bytes v -> mapped t = mapped v -> kept_regs v t [RAX] -> xmm_bits t = xmm_bits v ->
  stores v (set_xmm r z t) [LocXmm (xmm_reg i)].
Proof.
  intros I E B M G X. split; [exact B|]. split; [exact M|]. split.
  - intros q Away. apply G. cbn [In] in *. tauto.
  - split.
    + intros n q Q _. apply G. destruct Q as [F|[F|[F|[F|[]]]]]; inversion F; cbn; intuition discriminate.
    + intros j q J D Away. unfold set_xmm. cbn [xmm_bits]. destruct (xmm_eq q r) as [->|Ne]; [|now rewrite X].
      destruct (xmm_name i I) as (p & P & N). destruct (xmm_name j J) as (q & Q & K).
      exfalso. apply Away. left. congruence.
Qed.

Lemma to_lane {rt code} (a : addresses rt code) c lo l v k i r z : Layout.float_class k = true ->
  0 <= i < 8 -> xmm_register (xmm_reg i) = Some r -> wrap (width_of k) z = z -> get_reg S64 RAX v = z ->
  moves a c lo l v (to_xmm k "a" (xmm_reg i)) (set_xmm r z v).
Proof.
  intros Float Range Name Fits Value.
  assert (Decode : file_decode code (ins0 (Layout.xmm_move k)
    [reg (reg_name "a" (match k with Single => true | _ => false end));reg (xmm_reg i)]) =
    Some (Extra (Scalar (ToXmm (width_of k) RAX r)))).
  { assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
    destruct k; try discriminate; repeat destruct H as [H|H]; subst i; inversion Name; reflexivity. }
  unfold to_xmm,ins0 in *. do 3 eexists. split; [reflexivity|]. split.
  - eexists. split; [exact Decode|intros; discriminate].
  - intros h pc. rewrite (proj1 (scalar_progress a h pc _ _ _ Decode)). cbn [xmm_step].
    assert (Read : get_reg (width_of k) RAX v = z).
    { rewrite <- Value in Fits |- *. unfold get_reg in *. rewrite wrap_narrower in Fits by (destruct k; cbn; lia). exact Fits. }
    now rewrite Read.
Qed.
