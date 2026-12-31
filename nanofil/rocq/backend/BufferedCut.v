(** The [[fast-generic-convention|adapter]] has already passed the argument packet to the private body
    when the body reaches its first instruction. Only after the prologue
    can we describe its machine [[frame]] as a running frame. *)
From Backend Require BufferedFrame FixedSender.
From Backend Require BufferedOrigin.
From Stdlib Require Import String List ZArith Lia Bool.
From Backend Require FixedAnchor FixedActivation.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64File Amd64AuditCompiler Amd64ProcedureLoop Gimso Located SelectTerms SelectRep SelectRuntime SelectRouting.
From Backend Require OpenIR ImageOrigin ImageEntering SelectInv SelectRetained SelectLocalState
  SelectLiveness LocatedReplay RootKind OpenLocated Ledger PacketBodyCut SelectHomes.
From Backend Require Import Plan Regs Amd64Word SelectMoves SelectFragment SelectDriver SelectImportLane SelectRelease.
From Backend Require SelectCall.
Import ListNotations.

Section Cuts.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).

(** A wide return can write two stack slots. The private caller owns
    those writes, but the public call still owns the heap. The stores
    must leave the adapter's saved registers and return address intact.
    The caller finishes both moves before the next ordinary instruction. *)
Definition wide_post o inner l u v := FixedSender.backed o v /\
  (exists s, SelectInv.active_frame w md os a inner s l v /\ local_bytes s u v) /\
  SelectRetained.resident w md o l v /\ SelectLocalState.live w md o l v.

Definition pending_moves o inner l u rc pop d := match d with
  | General _ => SelectInv.pending_moves w md os a inner l u rc pop d
  | Longs x y => forall h, let t := released pop h u in get_reg S64 RAX t = 0%Z /\
    forall g, exists mid v, moves a inner (layout_of md) l (SelectCall.tested g t) (rstore_key rc "rdx" (KTmp x)) mid /\
      get_reg S64 RCX mid = get_reg S64 RCX t /\
      moves a inner (layout_of md) l mid (rstore_key rc "rcx" (KTmp y)) v /\ wide_post o inner l u v
  | Lane p n => forall h, let t := released pop h u in get_reg S64 RAX t = 0%Z /\
    forall g, exists v, moves a inner (layout_of md) l (extracted p g t) (rstore_key rc "rax" (KTmp n)) v /\
      wide_post o inner l u v
  end.

(** At the start of an item the usual phase describes the private
    machine. Inside a call the return address selects its result moves.
    A pointer still follows the separate rule for its pending lower. *)
Definition phase_at (skip : list name) o inner l pc u := match skip with
  | [] => (item_start os md pc /\ SelectInv.phase w md os a inner l pc u) \/
      (SelectInv.resume_suffix md os pc /\ SelectInv.frame_ready l /\ exists rc d pop,
       (0 <= pop <= stack_slack - 16)%Z /\
       SelectInv.channel_window md os (lc_frame l) (lc_callers l) rc (channels_of d) pop pc /\
       pending_moves o inner l u rc pop d)
  | _ => SelectInv.phase_at w md os a skip inner l pc u
  end.

(** The public record owns the IR path, heap and budget. The private
    record determines the machine phase, including an unfinished pointer
    result. Both views skip the same pending destination. *)
Context (tail : function_call -> function_call -> Prop) (how : BufferedOrigin.binding).
Record current (allow_locals : bool) (sites : function_call -> Prop) (skip : list name) o inner l pc v : Prop := {
  ready : FixedSender.ready w md o how;
  outside : returns_outside a o /\ sites o;
  label : exists p, label_pc (output_lines os) (call_label o) = Some p;
  program : SelectInv.program_ok md ge;
  path : SelectLiveness.reached md ge o l;
  replay : LocatedReplay.replay md ge o l;
  mapping : FixedSender.backed o v;
  base : BufferedFrame.anchor w md os a tail o inner v;
  body : lc_callers l = [] -> SelectInv.frame_ready l;
  phase : phase_at skip o inner l pc v;
  roots : SelectRetained.resident_with skip w md o l v;
  locals : SelectLocalState.live w md o l v;
  bank : SelectInv.balance w allow_locals o (lc_frame l) (lc_callers l) (lc_mem l)
}.
End Cuts.

(** The fixed label selects the same stack and saved words that the entry proof established. *)
Lemma fixed w md os rt (a : addresses rt (output_lines os)) how c inner u : FixedActivation.fixed_buffer c = true ->
  BufferedFrame.anchor w md os a (FixedAnchor.tail w md os a how) c inner u = FixedAnchor.anchor w md os a how c inner u.
Proof.
  unfold FixedActivation.fixed_buffer,BufferedFrame.anchor. intros H.
  apply andb_true_iff in H as [_ N]. apply negb_true_iff in N. now rewrite N.
Qed.
