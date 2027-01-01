(** A variadic adapter already borrows the stack that holds its arguments.
    The rule for buffered callers can use that same loan and the same
    record of where execution stopped. *)
From Stdlib Require Import List Bool String ZArith Relations.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Regs Amd64Compiled Amd64Machine Amd64Flow Amd64ProcedureLoop Amd64File
  Located Gimso SelectTerms SelectRuntime SelectRep SelectInv SelectDriver SelectTrack
  SelectCrossEdge FunctionImage ImageViews Amd64AuditCompiler SelectFile SelectRouting.
From Backend Require BufferedBase BufferedFrame BufferedOrigin FixedSender ImageOrigin RootCut RootKind
  BufferedCut PacketTransfer PacketRoot AdapterCases.
Import ListNotations.
Section Bridge.
Context (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (m : routing a) (c : function_call).
Hypothesis Test : PacketRoot.adapter c = true.
Hypothesis Initial : ImageOrigin.facts w md c.
Lemma bridge skip inner l p u :
  RootCut.current w md os a ge true (RootKind.support w md os a m) skip c inner l p u <->
  BufferedBase.current w md os a BufferedOrigin.ordinary ge (BufferedBase.support w md os a m) skip c inner l p u.
Proof.
  assert (Support : RootKind.support w md os a m c = BufferedBase.support w md os a m c).
  { unfold RootKind.support,BufferedBase.support,ImageOrigin.lender,BufferedOrigin.lender,BufferedOrigin.buffered. now rewrite Test. }
  assert (Loan : BufferedOrigin.lent c = ImageOrigin.lent c).
  { unfold BufferedOrigin.lent,BufferedOrigin.buffered,ImageOrigin.lent. rewrite Test.
    unfold PacketRoot.lent,PacketRoot.stack_end. now rewrite Test. }
  assert (Phase : RootCut.phase_at w md os a skip c inner l p u <-> BufferedCut.phase_at w md os a skip c inner l p u).
  { destruct skip; [|reflexivity]. cbn [RootCut.phase_at BufferedCut.phase_at]. unfold RootCut.pending_moves,BufferedCut.pending_moves,RootCut.wide_post,BufferedCut.wide_post.
    unfold ImageOrigin.backed,FixedSender.backed. rewrite Loan. reflexivity. }
  split; intros [Ready [Out Site] Label Program Path Replay Map Anchor Body At Roots Locals Bank]; constructor; try assumption.
  - split; [|exact I]. unfold BufferedOrigin.source,BufferedOrigin.fixed_buffer. rewrite Test,andb_false_r. destruct Ready as [R _ _]. unfold ImageOrigin.source in R. now rewrite Test in R.
  - rewrite <- Support. now split.
  - unfold FixedSender.backed. rewrite Loan. exact Map.
  - unfold BufferedFrame.anchor. now rewrite Test.
  - exact (Body Test).
  - now apply Phase.
  - rewrite Support. now split.
  - unfold FixedSender.backed in Map. rewrite Loan in Map. exact Map.
  - unfold BufferedFrame.anchor in Anchor. now rewrite Test in Anchor.
  - intros _. exact Body.
  - now apply Phase.
Qed.
End Bridge.
