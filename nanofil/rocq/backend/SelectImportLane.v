(** A floating-point return travels through XMM0. The caller copies
    only the low lane to RAX before it saves the full word. A single
    therefore has zeroes in the upper half of its stack slot. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AllocatedHome Amd64StaticUsesLines
  Amd64Xmm Amd64File Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectMoves
  SelectCall SelectStack SelectResult SelectAdapterFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition lane_class p := match p with SingleLane => Single | DoubleLane => Double end.
Inductive output := General (d : SelectResult.destination) | Lane (p : precision) (d : name) | Longs (x y : name).
Definition channels_of dest := match dest with
  | Longs x y => ChSlots [KTmp x; KTmp y]
  | General d => result_slots d | Lane p d => ChFloat (lane_class p) d end.
Definition binding_of rc dest := match dest with
  | Longs x y => CTuple [(x,L);(y,L)]
  | General d => result_binding rc d | Lane p d => CResult d (lane_class p) end.
Definition type_of rc dest := match dest with
  | Longs _ _ => RTuple [L;L]
  | General d => result_type rc d | Lane p _ => RClass (lane_class p) end.
Definition home_of pm rc dest := match dest with
  | Longs _ _ => False
  | General d => call_home pm rc d
  | Lane p d => In (d,lane_class p) (pm_temps pm) /\ temp_is_w rc d = false /\
      match nm_find d (rc_reg rc) with
      | Some r => pm_home pm d = HReg r
      | None => exists e, slot (rc_cx rc) (KTmp d) = Some e /\ pm_home pm d = HSlot e end end.

Definition dynamic_home pm rc dest := match dest with
  | General _ | Lane DoubleLane _ => home_of pm rc dest
  | _ => False end.

(** A plain result or pointer pair keeps the original return channel,
    pending binding, type and caller home. Only a lane uses XMM0. *)
Lemma general_continuation pm rc d :
  channels_of (General d) = result_slots d /\ binding_of rc (General d) = result_binding rc d /\
  type_of rc (General d) = result_type rc d /\ (home_of pm rc (General d) <-> call_home pm rc d).
Proof. now repeat split. Qed.

Definition extracted p h v := set_reg (lane p) RAX (xmm_bits v XMM0) (tested h v).

Lemma extracted_word p h v : get_reg S64 RAX (extracted p h v) = read_lane p XMM0 v.
Proof.
  unfold extracted,get_reg,read_lane. destruct p; cbn [lane];
    rewrite ?regs_set_reg_32,?regs_set_reg_64,wrap_wider by (cbn; lia); reflexivity.
Qed.

Lemma resume_lane {result : FileCall.exit_contract} {rt code} (a : addresses rt code) c ge lo pc v rc d p l
    (post : machine -> Prop) :
  get_reg S64 RAX v = 0 -> (forall h, exists t, moves a c lo l (extracted p h v)
    (rstore_key rc "rax" (KTmp d)) t /\ post t) ->
  fragment result a c ge lo (fun dst next u => dst = None /\ next = l /\ post u)
    (rfast_result rc Registers (ChFloat (lane_class p) d)) pc l v.
Proof.
  intros Clear End. unfold rfast_result. apply result_test; [now apply clear_bit|]. intro h.
  destruct (End h) as (t & Save & Done).
  unfold from_xmm. cbn [app].
  assert (Decode : file_decode code (ins0 (Layout.xmm_move (lane_class p))
    [reg "xmm0";reg (reg_name "a" (match lane_class p with Single => true | _ => false end))]) =
    Some (Extra (Scalar (FromXmm (lane p) XMM0 RAX)))) by (destruct p; reflexivity).
  split.
  - exists (Extra (Scalar (FromXmm (lane p) XMM0 RAX))). split; [exact Decode|intros; discriminate].
  - intro g. rewrite (proj1 (scalar_progress a g _ _ _ _ Decode)). exists l. split; [apply rt_refl|].
    left. split; [reflexivity|]. eapply complete_move; [exact Save|apply rt_refl|now repeat split].
Qed.
