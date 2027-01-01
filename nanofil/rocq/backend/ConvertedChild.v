(** A direct call from a converted body keeps the original packet and
    return contract. Only the active [[frame]] and the place where the
    next instruction reads its arguments change. *)
From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Amd64Word Amd64Machine Amd64Flow Amd64Procedure Amd64File Amd64Compiled
  Amd64AuditCompiler Located Gimso SelectTerms SelectRep SelectRuntime SelectDriver SelectInv SelectRouting SelectFamilies SelectReturn.
From Backend Require BufferedAccess BufferedOrigin BufferedArrival BufferedArrivalSetup FixedSender BufferBody BufferEntry
  ConvertedCut ConvertedDelivery ConvertedInvoke RemoteReplay MissEntry LinkedIR PacketTransfer Ledger SelectRun
  SelectRetained SelectCall SelectResult SelectImportLane SelectBank.
Import ListNotations.
Local Open Scope Z_scope.

Section Child.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (ys : list Values.word) (call : call_site).
Let result := ConvertedDelivery.returned E w ge call.
Let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts os md).

(** The child has returned in the IR. The machine still owes the caller
    its stack adjustment, exception test and result move. *)
Definition pending origin l pc v := origin = c /\ local_objects (lf_fn (lc_frame l)) = [] /\
  frame_ready l /\ RemoteReplay.replay E md ge c ys l /\ RemoteReplay.replay LinkedIR.E_boundary md ge c ys l /\
  Ledger.account w (call_memory c) (lc_mem l) /\ balance w true c (lc_frame l) (lc_callers l) (lc_mem l) /\
  FixedSender.backed c v /\ SelectRetained.resident w md c l v /\
  exists root rc d pop, ConvertedCut.anchor w md os a c ys root v /\ ConvertedInvoke.direct md c root l v /\
    0 <= pop <= stack_slack - 16 /\
    result_window md os (lc_frame l) (lc_callers l) rc d pop pc /\
    pending_moves w md os a root l v rc pop (SelectImportLane.General (SelectResult.Plain d)).

Definition combined origin l pc v := ConvertedCut.initial E w md os a mode ge c ys call origin l pc v \/
  rep os md (ConvertedInvoke.nested E w md os a ge c ys) origin l pc v \/ pending origin l pc v.

Lemma inject (R : function_call -> lconfig -> nat -> machine -> Prop) :
  (forall d l p v, R d l p v -> combined d l p v) -> forall l pc u,
  run R c false l pc u -> run combined c false l pc u.
Proof.
  intros Add l pc u Steps. apply as_tree in Steps. apply as_tree.
  exact (SelectRun.carry_path a E E _ _ result result ge _ c _ R combined l false l pc u
    (fun _ _ _ _ _ H => H) (fun _ _ _ _ H => Add _ _ _ _ H) (fun _ _ _ _ _ H => H) Steps (rt_refl _ _ _)).
Qed.

Lemma local_call l pc u : run (rep os md (ConvertedInvoke.nested E w md os a ge c ys)) c false l pc u ->
  run combined c false l pc u.
Proof. apply inject. intros. right. now left. Qed.

Lemma local_exit : SelectCall.local_exit result.
Proof.
  split; [|intros; assumption]. intros d j v o m (_ & res & zs & ws & fr & fuel & ir & keep & flags & arr &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Restored & _). exact (proj1 Restored).
Qed.

Lemma setup K ro words rc root u : MissEntry.entry w md c K ro call ys words rc ->
  ConvertedCut.anchor w md os a c ys root u -> BufferedAccess.setup w md c root /\
  exists pc, caller_pc (call_machine root) = address_of a pc /\ line_at a (address_of a pc) = Some pc.
Proof.
  intros ((_ & Label & _ & Public & Preserve & _) & _ & _ & _ & _ & _ & _ & _ & Upper & _ & _ &
    (Low & Apart & Pages) & _ & Parents & _)
    (pl & addr & resume & _ & _ & _ & _ & Return & Lookup & _ & Loan & Saved & _).
  destruct Return as (Test & (Pop & _ & SP & Floor & Thread & Lim & Head & _) & Address & _).
  assert (Buffered : BufferedOrigin.buffered c = true) by (unfold BufferedOrigin.buffered; now rewrite Test).
  split; [constructor|now exists resume].
  - exact (conj Buffered (conj Preserve (conj (conj Low (conj Apart (conj Pages
      (conj (BufferBody.arrays_at_entry _ _ _ Public) Upper)))) (conj (ex_intro _ K Parents) (or_intror (conj Label Public)))))).
  - split; [lia|exact (conj Floor (conj Thread (conj Lim (conj Head Loan))))].
  - intros p H. apply Saved. unfold BufferedOrigin.lent in H. rewrite Buffered in H. exact (proj2 (PacketTransfer.physical_loan _ _ Test) H).
Qed.

Lemma keep root u v : ConvertedCut.anchor w md os a c ys root u ->
  (forall p, stack (call_machine root) <= p < stack (call_machine c) + 8 -> bytes v p = bytes u p) ->
  ConvertedCut.anchor w md os a c ys root v.
Proof.
  intros (pl & addr & resume & Plan & Zero & Fresh & Child & Return & Lookup & NoCuts & Loan & Saved & Old & Meta & Links & Bytes) Above.
  exists pl,addr,resume. repeat first [assumption | split]. intros p Range. rewrite Above by assumption. now apply Bytes.
Qed.

(** A child without local objects needs no allocation history for the
    converted arguments. Both replays follow the same block entry. *)
Theorem enter K ro words rc x l pc u : honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  program_ok md ge -> MissEntry.entry w md c K ro call ys words rc -> fam_entry x = true -> site os md x l pc ->
  local_objects (lf_fn (lc_frame l)) = [] -> ConvertedInvoke.nested E w md os a ge c ys c l pc u ->
  run combined c false l pc u.
Proof.
  intros Honest Built Program Entry Ok Site NoneHere
    (_ & NE & Actual & Replay & Account & Bank & Map & Roots & Live & At & root & Anchor & Phase & Direct).
  destruct (setup _ _ _ _ _ _ Entry Anchor) as [Ready Lookup].
  pose proof (proj1 (proj1 Entry)) as Parent.
  refine (BufferedArrival.fixed w md os a ge mode result local_exit x c root l pc u combined Honest Built
    (proj1 (BufferedAccess.public _ _ _ _ Ready)) Ok Site _ NE Phase _).
  - constructor; try assumption. contradiction.
  - intros next j v Next Path Mem Nonempty Private Above Back Start Stage New Alive Budget CS Fn Level.
    right. left. split; [exact Next|]. split; [reflexivity|]. split; [exact Nonempty|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Actual Path)|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Replay Path)|].
    split; [now rewrite Mem|]. split; [exact Budget|]. split; [exact Back|]. split; [exact New|].
    split; [exact Alive|]. split; [exact Start|]. exists root. split; [exact (keep _ _ _ Anchor Above)|].
    split; [exact Stage|]. unfold ConvertedInvoke.direct. now rewrite CS,Fn,Level.
Qed.
End Child.
