(** The private body returns to the adapter inside the same file. We
    recover this address and preserve the saved bytes as the body runs. *)
From Stdlib Require Import List ZArith Relations.
From Backend Require Import Amd64AuditCompiler SelectReturn Amd64Machine Amd64Flow Amd64File Amd64ProcedureLoop Gimso SelectRuntime SelectRep.
From Backend Require ImageOrigin RootKind RootSaved PacketRoot.
Section Carry.
Context (w : world) (md : Syntax.module) (os : list (list (list Asm.line))) {rt : linkage} (a : addresses rt (output_lines os)) (c b : function_call).
Hypothesis A : PacketRoot.adapter c = true.
Lemma setup u : ImageOrigin.facts w md c -> RootKind.anchor w md os a c b u -> RootSaved.setup w md c b.
Proof.
  unfold RootKind.anchor. rewrite A.
  intros [Ready _ _] (pl & i & pc & P & E & F & B & (_ & Frame & _) & L & C & D & M & U & T & H & Keep).
  unfold ImageOrigin.source in Ready. unfold ImageOrigin.backed,ImageOrigin.lent in M. rewrite A in Ready,M.
  constructor; try assumption; [exact (conj A (conj Frame D))|now rewrite B].
Qed.
Lemma lookup u : RootKind.anchor w md os a c b u -> exists pc,
  caller_pc (call_machine b) = address_of a pc /\ line_at a (address_of a pc) = Some pc.
Proof.
  unfold RootKind.anchor. rewrite A. intros (pl & i & pc & _ & _ & _ & _ & (_ & _ & PC & _) & L & _).
  now exists pc.
Qed.
Lemma carry u v : RootSaved.setup w md c b -> RootKind.anchor w md os a c b u ->
  clos_refl_trans _ (RootSaved.write w md c b) u v -> RootKind.anchor w md os a c b v.
Proof.
  unfold RootKind.anchor. rewrite A.
  intros S (pl & i & pc & P & E & F & B & R & L & C & D & M & U & T & H & Keep) Writes.
  exists pl,i,pc. repeat first [split; [assumption|] | exact (RootSaved.across _ _ _ _ S _ _ Writes Keep)].
Qed.
End Carry.
