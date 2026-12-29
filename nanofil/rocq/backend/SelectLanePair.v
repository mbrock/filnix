(** A scalar SSE instruction takes its operands in XMM0 and XMM1.
    Both loads pass through RAX. The second must preserve the first
    operand, and neither may overwrite a live [[capability]]. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ieee Ops Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome Amd64Xmm
  Amd64StaticUsesLines Amd64File Located LocatedFloat SelectRep SelectFile SelectMoves SelectLet
  SelectCompare SelectALU SelectSpill SelectScratch SelectLanes SelectDriver.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition pair_load rc p x y := rfloat_load rc x (floating p) "xmm0" ++ rfloat_load rc y (floating p) "xmm1".
Definition loaded_pair p u x y v := unchanged u v RAX /\ read_lane p XMM0 v = x /\ read_lane p XMM1 v = y.

Lemma load_pair {rt code} (a : addresses rt code) c lo l rc p x y left right u :
  let z := lane p in locate rc x = Some left -> locate rc y = Some right ->
  allowed rc c (lc_mem l) u z left -> allowed rc c (lc_mem l) u z right ->
  trace a c lo l (pair_load rc p x y) u (loaded_pair p u (read_input z left u) (read_input z right u)).
Proof.
  intros z X Y Left Right. assert (Size : width (short p) = z) by (destruct p; reflexivity).
  assert (Load : forall arg name, rfloat_load rc arg (floating p) name =
    rload rc arg (int_class (short p)) "a" ++ to_xmm (floating p) "a" name).
  { intros arg name. destruct p,arg; reflexivity. }
  set (v := set_reg S64 RAX (read_input z left u) u).
  set (w := xmm_step (ToXmm z RAX XMM0) v).
  assert (Access : allowed rc c (lc_mem l) w z right /\ read_input z right w = read_input z right u).
  { pose proof (after_stage rc c (lc_mem l) u z right RAX (read_input z left u) (or_introl eq_refl) Right) as H.
    destruct right as [r|off|n]; try exact H. destruct H as [[entry Slot] Same]. split; [|exact Same].
    exists entry. exact (slot_access_after rc c entry (lc_mem l) v w off z Read Slot eq_refl eq_refl eq_refl). }
  destruct Access as [Access Same]. unfold pair_load. rewrite !Load.
  rewrite <- Size in Left,Access.
  eapply trace_app with (mid:=eq w).
  - eapply trace_app with (mid:=eq v).
    + eapply trace_move; [exact (stage_operand a c lo l rc x left (short p) "a" RAX u X Left (or_introl (conj eq_refl eq_refl)))|].
      now rewrite Size.
    + intros r <-. eapply scalar_trace with (ops:=[ToXmm z RAX XMM0]); [unfold z; destruct p; repeat constructor|reflexivity].
  - intros w0 <-. set (t := set_reg S64 RAX (read_input z right u) w). eapply trace_app with (mid:=eq t).
    + eapply trace_move; [exact (stage_operand a c lo l rc y right (short p) "a" RAX w Y Access (or_introl (conj eq_refl eq_refl)))|].
      now rewrite Size,Same.
    + intros r <-. eapply scalar_trace with (ops:=[ToXmm z RAX XMM1]); [unfold z; destruct p; repeat constructor|].
      split.
      * split; [reflexivity|]. split; [reflexivity|]. intros r _ Ne.
        change (get_reg S64 r t = get_reg S64 r u). unfold t. rewrite get_set_reg_other by exact Ne.
        change (get_reg S64 r v = get_reg S64 r u). now apply get_set_reg_other.
      * split; [exact (lane_input p u _ (input_range _ left u))|].
        change (wrap z (wrap S64 (get_reg z RAX t)) = read_input z right u).
        unfold t. rewrite get_set_reg_same,wrap_narrower,wrap_wrap by (unfold z; destruct p; cbn; lia). apply input_range.
Qed.

Lemma pair_form code rc p x y : Forall (fun line => uninterrupted (outside_code code) line = true) (pair_load rc p x y).
Proof.
  assert (Load : forall arg name, Forall (fun line => uninterrupted (outside_code code) line = true) (rfloat_load rc arg (floating p) name)).
  { intros arg name. pose proof (stage_form code rc arg (short p) "a") as H.
    destruct p,arg; apply Forall_app; split; first [exact H|repeat constructor]. }
  apply Forall_app. split; apply Load.
Qed.
