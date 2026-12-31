(** An adapter reads its arguments before the compiled body starts.
    We use the entry frame for those reads and the matching IR state
    for each subsequent instruction, including a converted packet. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage
  ImageViews ImageExtended SelectDriver SelectFile OpenLocated.
From Backend Require JointPolicy JointInvariant JointFamilies PacketRun BufferedOrigin PacketRoot SelectTyped LocatedLive
  LocatedTyped SelectLiveness BufferEntry PacketDriver DirectManifest NextChoice LinkedIR.
Import ListNotations.

(** A converted packet supplies its own frame. For an ordinary call,
    the arguments cover every named parameter and validation gives
    the function an entry block. *)
Section PrivateRoots.
Context {extra : list Values.ptr}.
Lemma frame w md c how : validated md -> BufferedOrigin.source w md c how ->
  In (IFunc (call_function c)) md /\ exists fr,
    BufferedOrigin.entry_frame how (call_function c) (call_arguments c) = Some fr.
Proof.
  intros V S. destruct how as [|ys xs].
  2: { destruct S as (M & _ & _ & _ & _ & site & words & K & ro & fr & _ & F). split; [exact M|now exists fr]. }
  cbn [BufferedOrigin.source] in S. destruct (BufferedOrigin.fixed_buffer c).
  { destruct S as (_ & site & xs & (M & Fixed & _ & _ & _ & _ & _ & _ & _ & words & K & ro & fr & _ & F & _) & _).
    split; [exact M|]. exists fr. cbn [BufferedOrigin.entry_frame]. unfold packet_frame,call_frame in *. now rewrite Fixed in F |- *. }
  assert (A : In (IFunc (call_function c)) md /\ LocatedTyped.canonical_args (call_function c) (call_arguments c)).
  { cbn [BufferedOrigin.source] in S. destruct (PacketRoot.adapter c).
    - destruct (PacketRoot.Generic.initial_call _ _ _ S) as (M & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
        args & pl & rc & K & ro & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Args) & _). now split.
    - destruct (SelectTyped.fixed_inputs _ _ _ V S) as (M & _ & _ & Args). now split. }
  destruct A as [M Args]. split; [exact M|]. destruct (LocatedLive.facts _ _ V M) as (b & bs & B & _).
  unfold LocatedTyped.canonical_args in Args. apply Forall2_length in Args. rewrite length_map,length_firstn in Args.
  cbn [BufferedOrigin.entry_frame]. unfold call_frame. rewrite B. destruct (Nat.ltb _ _) eqn:Test;
    [apply Nat.ltb_lt in Test; lia|eexists; reflexivity].
Qed.

Section Image.
Context {count:nat}.
Context {pointer : JointInvariant.test count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let L := NextChoice.links files owner.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.

(** The allocator must give one IR state for all the instruction's
    memory operands. The original words in a variadic [[snapshot]]
    can differ from the arguments bound to named parameters. *)
Lemma access i c how p u l : let A := files i in built A -> In (IFunc (call_function c)) (program A) ->
  JointPolicy.path (private:=extra) raw V providers i how (JointInvariant.initial raw V providers i c) l ->
  (forall op suf args, nth_error (code A) p = Some (Ins op suf args) ->
    permitted BufferEntry.owned (addr A) (layout_of (program A)) c l u (Ins op suf args)) ->
  recognised (code A) p /\ exists ir, BufferedOrigin.reaches_from how (LinkedIR.E_link_roots extra L) (env A) c ir /\
    forall a, amd64_attempts (addr A) p u a -> owns BufferEntry.owned (rt A) (code A) c ir u a \/ capability_permits ir a.
Proof.
  intros A (Valid & [Plain Reads] & _ & Env) Member (s & (fr & st & fuel & _ & Frame & Load & ->) & Path) Permit.
  split; [intros op suf args At; destruct (Permit _ _ _ At) as (o & Decode & _); now exists o|].
  pose (args := match how with BufferedOrigin.ordinary => (call_arguments c,call_arguments c)
    | BufferedOrigin.packet ys xs => (ys,xs) end).
  assert (F : packet_frame (call_function c) args = Some fr) by (destruct how; exact Frame).
  destruct (PacketRun.packet_run (LinkedIR.E_link_roots extra L) _ Valid Plain Reads (env A) _ _ _ _ _ _
    (proj1 (environment_base _ _ _ Env)) Member F Load l Path) as (ir & Run & Inv & Cut).
  assert (Match : LocatedAllocation.matches (layout_of (program A)) ir l).
  { pose proof (proj1 (environment_base _ _ _ Env)) as Eq.
    rewrite <- Eq in Valid,Plain,Reads,Inv |- *.
    exact (proj1 (LocatedLive.observe _ _ (env A) _ _ (SelectLiveness.needed_layout _ Valid Plain Reads) Valid Inv)). }
  exists ir. split; [exists fr,fuel; now split|].
  intros a (op & suffix & operands & effect & At & Decode & Touch).
  destruct (Permit _ _ _ At) as (o & Dec & Operands). rewrite Decode in Dec. injection Dec as <-.
  destruct (Operands _ _ _ Touch) as [Own|[Cache|(_ & _ & Access)]].
  - left. left. destruct Match as (_ & _ & Mem & _). rewrite Mem. exact Own.
  - left. right. destruct a. destruct Cache as [ReadAt|[ReadAt|[ReadAt|ReadAt]]]; auto 6.
  - destruct Access as [Operand|Other].
    { right. left. exact (access_matches _ _ _ _ _ _ Match Operand). }
    destruct Match as ((Fn & _ & _ & Point) & _ & Mem & _ & Use).
    destruct Other as [Snapshot|[Cursor|Header]].
    + right. right. cbn zeta. rewrite Fn,Point,Mem. left.
      destruct Snapshot as (R & Width & Var & label & b & j & AtEntry & Binding & Rest).
      split; [exact R|]. split; [exact Width|]. split; [exact Var|]. exists label,b,j.
      split; [exact AtEntry|]. split; [now rewrite <- (Cut label AtEntry Var)|exact Rest].
    + right. right. cbn zeta. rewrite Fn,Point,Mem. right.
      destruct Cursor as (R & label & d & k & q & rest & j & ptr & x & next & Here & Binding & Rest).
      split; [exact R|]. exists label,d,k,q,rest,j,ptr,x,next. split; [exact Here|]. split; [|exact Rest].
      rewrite <- (Use _ q (loses_same _ _)); [exact Binding|rewrite Here; now left].
    + left. right. right. right. right. right. cbn zeta. rewrite Fn,Point.
      destruct Header as (R & q & ptr & cap & b & Test & Binding & Rest).
      split; [exact R|]. exists q,ptr,cap,b. split; [exact Test|]. split; [|exact Rest].
      rewrite <- (Use _ q (loses_same _ _)); [exact Binding|now apply (SelectTerms.checked_use _ _ _ Test)].
Qed.

(** An instruction that returns must satisfy the continuation saved
    when the caller suspended. Only the first call can leave the image. *)
Theorem audit : (forall i, built (files i)) ->
  JointFamilies.Audit (extra:=extra) raw locate units relocate V providers start first Linked Services pointer.
Proof.
  intros Good rest i caller D c how p u [(-> & _ & (_ & _ & Source & _) & Finish & Current)|
    (_ & state & Now & Visit)] Full.
  2: exact (proj1 (Visit p u Now) Full).
  destruct (frame _ _ _ _ (proj1 (Good i)) (proj1 Source)) as [Member Frame].
  pose (policy := JointInvariant.policy (extra:=extra) pointer raw locate units relocate V providers start first i D).
  pose (result := fun _ : BufferedOrigin.binding => PacketDriver.result (extra:=extra) raw V providers i D c).
  pose (init := JointInvariant.initial raw V providers i c).
  destruct (JointPolicy.audit (private:=extra) raw locate units relocate V providers i D how policy Linked (Services i) c
    (fun _ => BufferEntry.owned) result init (fun r t l => access i c how r t l (Good i) Member)
    p u (Good i) Member Frame Current) as (Rec & Prog & Access).
  pose proof (JointPolicy.exiting (private:=extra) raw locate units relocate V providers i D how policy Linked (Services i) c
    (fun _ => BufferEntry.owned) result init (PacketDriver.returning (extra:=extra) raw V providers i D c) p u) as Exit.
  split; [exact Rec|]. split; [exact Prog|]. split.
  - intros op suf args h x v At Step.
    destruct (Exit op suf args h _ v Current At Step) as (-> & Gone & Report).
    specialize (Finish v Report). rewrite Gone in Finish. exact Finish.
  - split; [|exact Access]. intros op suf args h j q v At Step Space.
    destruct (Exit op suf args h _ v Current At Step) as [Hit Report].
    specialize (Finish v Report). rewrite Hit in Finish. exact (Finish Space).
Qed.
End Image.
End PrivateRoots.
