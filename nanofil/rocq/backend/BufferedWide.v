(** A wide result can fill two slots in the private [[frame]]. The
    caller resumes only after both stores preserve the public roots. *)
From Backend Require OpenIR SelectRuntime SelectFamilies BufferedChannel BufferedScalar BufferedSettle
  BufferedFrame BufferedOrigin.
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Machine Amd64Flow Amd64ProcedureLoop
  Amd64AuditCompiler Amd64Compiled Amd64File Located Gimso SelectLayout SelectFile SelectRep SelectFragment
  SelectEntry SelectCall SelectDriver SelectStack SelectReturn SelectMoves SelectReservation SelectRelease
  SelectAdapterFrame SelectRouting Amd64Procedure Amd64LoopGuard SelectInv SelectImportLane.
Import ListNotations.
Local Open Scope nat_scope.
Section File.
Context (how : BufferedOrigin.binding).
Context (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (m : routing a) (c : function_call).

(** The return address lies inside a call. It cannot also start a new
    item, so the private machine must be waiting for result moves. *)
Lemma resume : BufferedOrigin.buffered c = true -> SelectRuntime.origin_links w rt ->
  force_pieces (module_code_allocated md) = Some os ->
  BufferedSettle.handles E w md os a ge m c how [] (fun _ p => resume_suffix md os p).
Proof.
  intros Test Origins Built x l pc u inner Site Cut Reach Resume Now Path Bank.
  pose proof Now as [Ready External Origin Program Run Replay Map Anchor _ Phase _ _ Balance].
  destruct Phase as [[(y & Y & ->) _]|(_ & Frame & rc & d & pop & Room & Window & Pending)].
  { exact (False_rect _ (SelectFamilies.fresh_cut md os Built y Y Resume)). }
  destruct (match d with General _ => true | _ => false end) eqn:Plain.
  { destruct d as [[n|n]| | ]; try discriminate; [|contradiction].
    exact (BufferedScalar.scalar how E w md os a ge m c inner l pc u rc n pop Test Origins Now Path Bank Frame Room Window Pending). }
  destruct Window as (Here & Interior & Exit).
  set (lines := (release pop ++ rfast_result rc Plan.Registers (channels_of d))%list) in *.
  assert (Nonempty : lines <> []) by (unfold lines,release; destruct (pop >? 0)%Z,d as [[[n|]|n]| | ]; discriminate).
  assert (Moves : fragment BufferedChannel.no_return a inner ge (layout_of md) (fun dst next v =>
    dst = None /\ next = l /\ BufferedCut.wide_post w md os a c inner l u v) lines pc l u).
  { apply release_step; [exact Room|]. intro h. destruct d as [|p n|x1 y]; [discriminate| |];
      destruct (Pending h) as [Clear Save].
    - exact (resume_lane a inner ge (layout_of md) _ _ rc n p l _ Clear Save).
    - cbn [channels_of rfast_result rreg_slot_stores_acc]. apply result_test; [now apply clear_bit|]. intro g.
      destruct (Save g) as (mid & v & (op & suf & args & First & Safe & Step) & _ & Second & Done).
      pose proof Second as (op' & suf' & args' & Last & _). rewrite First,Last. rewrite Last in Second.
      split; [exact Safe|]. intro k. rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
      eapply complete_move; [exact Second|apply rt_refl|exact (conj eq_refl (conj eq_refl Done))]. }
  refine (BufferedChannel.finish how E w md os a ge m c Test inner l pc u lines _ Anchor Ready Nonempty
    (result_stays m rc pop d) Here Interior Moves _).
  intros dst next v j (-> & -> & Back & (s & State & Local) & Kept & Alive) Dst. cbn [destination] in Dst. subst j.
  apply BufferedChannel.channel; [exact Exit|]. intros j Start. exists inner. split; [|now split]. constructor; try assumption.
  - exact (proj2 (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ State)) v Local).
  - intros _. exact Frame.
  - left. split; [exact Start|apply running; eauto].
Qed.
End File.
