(** Scalar conversions use the low lane of XMM0 between two cuts.
    The other bits can contain anything. A move back to EAX clears
    the high half of RAX before the emitter stores a single-precision
    result in a slot that may once have held a long integer. Neither
    lane holds a [[capability]] across the conversion. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ieee Ops Semantics.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome Amd64Xmm
  Amd64StaticUsesLines Amd64File Located LocatedFloat SelectRep SelectFile SelectMoves SelectLet
  SelectCompare SelectALU SelectSpill SelectScratch.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive conversion := SignedInput (half : bool) | UnsignedWord | Resize | SquareRoot | Reinterpret.
Definition floating p := match p with SingleLane => Single | DoubleLane => Double end.
Definition short p := match p with SingleLane => true | DoubleLane => false end.
Definition opposite p := match p with SingleLane => DoubleLane | DoubleLane => SingleLane end.
Definition source_class kind p := match kind with
  | SignedInput half => int_class half | UnsignedWord => W | Resize => floating (opposite p)
  | SquareRoot => floating p | Reinterpret => int_class (short p) end.
Definition source_half kind p := match source_class kind p with W | Single => true | _ => false end.
Definition conversion_op kind p := match kind with
  | SignedInput half => IntToFloat (int_class half) Signed | UnsignedWord => IntToFloat W Unsigned
  | Resize => match p with SingleLane => Truncd | DoubleLane => ExtF Single end
  | SquareRoot => Sqrt | Reinterpret => Cast end.
Definition converted kind p x := match kind with
  | SignedInput half => ieee_from_int (format_of p) (signed_at (width half) x)
  | UnsignedWord => ieee_from_int (format_of p) x
  | Resize => ieee_convert (format_of (opposite p)) (format_of p) x
  | SquareRoot => ieee_sqrt (format_of p) x | Reinterpret => x end.

Lemma conversion_value kind p x m :
  Ops.op_res (conversion_op kind p) (floating p) [WInt x] m = Some (OpRes (RVal (WInt (converted kind p x))) m).
Proof. destruct kind as [[]| | | |],p; reflexivity. Qed.

Lemma conversion_range kind p x : wrap (width (source_half kind p)) x = x ->
  wrap (lane p) (converted kind p x) = converted kind p x.
Proof.
  intro Small. pose proof (wrap_range (width (source_half kind p)) x) as Range. rewrite Small in Range.
  apply wrap_small. enough (fits (format_of p) (converted kind p x)) by (destruct p; assumption).
  destruct kind; cbn [converted]; try (unfold ieee_from_int; apply ratio_fits; [destruct (_ <? _); lia|lia|lia]);
    try apply convert_fits; try apply sqrt_fits; destruct p; exact Range.
Qed.

(** The processor preserves bits outside the destination lane. The
    following move reads only the lane it just wrote, even when it
    narrows a double to a single. *)
Lemma lane_written p x u : read_lane p XMM0 (write_lane p XMM0 x u) = wrap (lane p) x.
Proof.
  unfold read_lane,write_lane,set_xmm. cbn [xmm_bits]. destruct (xmm_eq XMM0 XMM0); [|contradiction].
  rewrite wrap_narrower by (destruct p; cbn; lia).
  rewrite wrap_add_r, <- wrap_add_l. unfold read_lane. rewrite wrap_sub_r,Z.sub_diag.
  rewrite Z.add_0_l. reflexivity.
Qed.

Definition lane_ops kind p :=
  let out := FromXmm (lane p) XMM0 RAX in
  match kind with
  | SignedInput half => [FromInteger p (width half) RAX XMM0;out]
  | UnsignedWord => [FromInteger p S64 RAX XMM0;out]
  | Resize => [ToXmm (lane (opposite p)) RAX XMM0;ChangeLane p XMM0 XMM0;out]
  | SquareRoot => [ToXmm (lane p) RAX XMM0;RootLane p XMM0 XMM0;out]
  | Reinterpret => [] end.

Definition decodes code line i := match line with
  | Ins _ _ _ => local_call code line = None /\ file_decode code line = Some (Extra (Scalar i))
  | _ => False end.

Lemma scalar_trace {rt code} (a : addresses rt code) c lo l lines ops u (post : machine -> Prop) :
  Forall2 (decodes code) lines ops -> post (fold_left (fun s op => xmm_step op s) ops u) ->
  trace a c lo l lines u post.
Proof.
  intro D. revert u. induction D as [|line i lines ops Match Rest IH]; intros u End; [exact End|].
  destruct line; try contradiction. destruct Match as [_ Decode]. split.
  - exists (Extra (Scalar i)). split; [exact Decode|]. intros addr n need Touch. discriminate.
  - intros h pc. exists (xmm_step i u). split; [exact (proj1 (scalar_progress a h pc _ _ _ Decode))|now apply IH].
Qed.

Lemma lane_input p u x : wrap (lane p) x = x ->
  read_lane p XMM0 (xmm_step (ToXmm (lane p) RAX XMM0) (set_reg S64 RAX x u)) = x.
Proof.
  intro Small. cbn [xmm_step]. rewrite get_set_reg_same,Small by (destruct p; cbn; lia).
  unfold read_lane,set_xmm. cbn [xmm_bits]. destruct (xmm_eq XMM0 XMM0); [|contradiction].
  now rewrite wrap_narrower by (destruct p; cbn; lia).
Qed.

Lemma lane_output p u x : get_reg S64 RAX (set_reg (lane p) RAX (xmm_bits (write_lane p XMM0 x u) XMM0)
  (write_lane p XMM0 x u)) = wrap (lane p) x.
Proof.
  rewrite <- lane_written with (u:=u). unfold read_lane,get_reg. destruct p; cbn [lane];
    rewrite ?regs_set_reg_32,?regs_set_reg_64,wrap_wider by (cbn; lia); reflexivity.
Qed.

Lemma lane_result kind p x u : wrap (width (source_half kind p)) x = x ->
  delivered u RAX (converted kind p x)
    (fold_left (fun s op => xmm_step op s) (lane_ops kind p) (set_reg S64 RAX x u)).
Proof.
  intro Small. pose proof (conversion_range kind p x Small) as Range.
  assert (Wide : wrap S64 x = x) by (rewrite <- Small; apply wrap_wider; destruct (source_half kind p); cbn; lia).
  split.
  - destruct kind; cbn [lane_ops fold_left xmm_step]; split; [reflexivity|..];
      try reflexivity; split; [reflexivity|..]; try reflexivity; intros r Obs Ne;
      rewrite get_set_reg_other by assumption; try reflexivity; apply get_set_reg_other; assumption.
  - destruct kind as [half| | | |]; cbn [lane_ops fold_left xmm_step]; try rewrite lane_output.
    + now rewrite regs_set_reg_64,Wide.
    + rewrite regs_set_reg_64,Wide. assert (S : signed_at S64 x = x).
      { change (wrap S32 x = x) in Small. pose proof (wrap_range S32 x) as Bound. rewrite Small in Bound.
        unfold signed_at,sign_bit. rewrite Wide. destruct (Z.leb_spec (size_modulus S64 / 2) x); [cbn in *; lia|reflexivity]. }
      now rewrite S.
    + assert (S : wrap (lane (opposite p)) x = x) by (destruct p; exact Small).
      pose proof (lane_input _ u x S) as In. destruct p; cbn [opposite xmm_step] in In |- *; rewrite In; exact Range.
    + assert (S : wrap (lane p) x = x) by (destruct p; exact Small).
      pose proof (lane_input p u x S) as In. cbn [xmm_step] in In. rewrite In. exact Range.
    + now rewrite get_set_reg_same by easy.
Qed.

Definition lane_lines kind p :=
  let k := floating p in let out := from_xmm k "xmm0" "a" in
  match kind with
  | SignedInput half => convert_integer (int_class half) k ++ out
  | UnsignedWord => convert_integer L k ++ out
  | Resize => to_xmm (floating (opposite p)) "a" "xmm0" ++
      [ins0 (if short p then "cvtsd2ss" else "cvtss2sd") [reg "xmm0";reg "xmm0"]] ++ out
  | SquareRoot => to_xmm k "a" "xmm0" ++
      [ins0 (if short p then "sqrtss" else "sqrtsd") [reg "xmm0";reg "xmm0"]] ++ out
  | Reinterpret => [] end.

Lemma lane_decode code kind p : Forall2 (decodes code) (lane_lines kind p) (lane_ops kind p).
Proof. destruct kind as [[]| | | |],p; repeat constructor. Qed.

Definition conversion_lines rc kind p arg :=
  rload rc arg (int_class (source_half kind p)) "a" ++ lane_lines kind p.

Lemma conversion_trace {rt code} (a : addresses rt code) c lo l rc kind p arg src u :
  let z := width (source_half kind p) in
  locate rc arg = Some src -> allowed rc c (lc_mem l) u z src ->
  conversion_lines rc kind p arg <> [] /\ trace a c lo l (conversion_lines rc kind p arg) u
    (delivered u RAX (converted kind p (read_input z src u))).
Proof.
  intros z Arg Access. pose proof (stage_operand a c lo l rc arg src (source_half kind p) "a" RAX u Arg Access
    (or_introl (conj eq_refl eq_refl))) as Load. unfold conversion_lines. split.
  - intro E. apply app_eq_nil in E as [E _]. destruct Load as (op & suf & args & Eq & _). congruence.
  - eapply trace_app with (mid:=eq (set_reg S64 RAX (read_input z src u) u));
      [eapply trace_move; [exact Load|reflexivity]|]. intros v <-.
    eapply scalar_trace; [apply lane_decode|]. apply lane_result,input_range.
Qed.
