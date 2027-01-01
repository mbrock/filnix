(** A converted variadic function can call a fixed function in the
    same file. The machine suspends the private frame, but both IR
    executions still start with the original public [[snapshot]]. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Semantics ExternalMachine.
From Backend Require Import Asm Regs Layout Amd64Word Amd64Machine Amd64Flow Amd64Procedure Amd64File Amd64Compiled
  Amd64AuditCompiler Amd64StaticUsesLines Amd64Labels Located Gimso SelectTerms SelectRep SelectRuntime SelectDriver
  SelectInv SelectRouting SelectFamilies SelectLiveness.
From Backend Require DirectStack BufferedAccess BufferedOrigin BufferedInvoke BufferedCallRow FixedSender
  BufferBody BufferEntry ConvertedCut ConvertedDelivery ConvertedLive RemoteSnapshot RemoteReplay
  MissEntry LinkedIR OpenLocated PacketTransfer Ledger SelectLocalState SelectRetained SelectCall.
Import ListNotations.
Local Open Scope Z_scope.

Section Call.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv)
  (c : function_call) (ys : list Values.word).

(** Each suspended caller names its child and owns no local objects.
    The path measures all the frames from the same private entry. *)
Definition edge f g := local_objects f = [] /\ BufferedInvoke.origin md f g.
Definition direct base l v := DirectStack.path md edge c base (lf_fn (lc_frame l)) (lc_callers l) (BufferedAccess.level l v).

(** A child starts with a pending result in its caller. The adapter's
    saved registers stay above both frames. The collector can still
    find the caller's live pointers while the child runs. *)
Definition nested origin l pc v := origin = c /\ lc_callers l <> [] /\
  RemoteReplay.replay E md ge c ys l /\ RemoteReplay.replay LinkedIR.E_boundary md ge c ys l /\
  Ledger.account w (call_memory c) (lc_mem l) /\ balance w true c (lc_frame l) (lc_callers l) (lc_mem l) /\
  FixedSender.backed c v /\ SelectRetained.resident w md c l v /\ SelectLocalState.live w md c l v /\
  item_start os md pc /\ exists base, ConvertedCut.anchor w md os a c ys base v /\ phase w md os a base l pc v /\ direct base l v.

Lemma suspend effect l mid next : program_ok md ge -> In (IFunc (call_function c)) md ->
  RemoteReplay.replay effect md ge c ys l -> local_path ge (layout_of md) [] l mid ->
  lstep ge (layout_of md) mid next -> lc_mem next = lc_mem mid -> RemoteReplay.replay effect md ge c ys next.
Proof.
  intros Program Member Replay Path Step Same.
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Member Replay Path) as Old.
  refine (RemoteReplay.advance _ _ _ _ _ _ _ Program Member Old (OpenLocated.located_core _ _ _ _ _ Step) _ _ _).
  - apply Identity.persists_same. now rewrite Same.
  - rewrite Same. exact (proj1 Old).
  - rewrite Same. exact (proj1 (proj2 Old)).
Qed.

(** The packet or the child's allocated frame supplies the stack
    bound. Neither case needs a depth table from an ordinary entry. *)
Theorem push (mode : routing a) x site0 K ro words rc l pc u :
  honest w rt -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  program_ok md ge -> MissEntry.entry w md c K ro site0 ys words rc ->
  (forall i f pl ctx act, In (Item i f pl ctx act) (items md) -> (act = Entry \/ act = PrivateEntry) ->
    variadic_func f = false -> entry_ok f pl ctx = true) ->
  fam_call_for true md x = true -> BufferedCallRow.call_space md x = true -> site os md x l pc ->
  stays_on mode (emitted x) -> (ConvertedCut.first E w md os a ge c ys c l pc u \/
    (nested c l pc u /\ local_objects (lf_fn (lc_frame l)) = [])) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge site0) ge (layout_of md)
    (cuts os md) (rep os md nested) c false l pc u.
Proof.
  intros Honest Built Unique Program Entry0 Checks Call Space Site Stay From.
  pose proof Entry0 as ((Parent & Label & _ & Public & Preserve & _) & _ & _ & _ & _ & NoLoc & _ & _ & Upper & _ & _ &
    (Low & Apart & Pages) & _ & Parents & _).
  assert (Exit : SelectCall.local_exit (ConvertedDelivery.returned E w ge site0)).
  { split; [|intros; assumption]. intros d j v o m (_ & result & ys0 & ws & fr & fuel & ir & keep & flags & arr &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Restored & _). exact (proj1 Restored). }
  assert (State : local_objects (lf_fn (lc_frame l)) = [] /\
    RemoteReplay.replay E md ge c ys l /\ RemoteReplay.replay LinkedIR.E_boundary md ge c ys l /\
    Ledger.account w (call_memory c) (lc_mem l) /\ balance w true c (lc_frame l) (lc_callers l) (lc_mem l) /\
    (BufferedOrigin.buffered c = true -> FixedSender.backed c u) /\ SelectRetained.resident w md c l u /\
    SelectLocalState.live w md c l u /\ item_start os md pc /\
    exists root, ConvertedCut.anchor w md os a c ys root u /\ phase w md os a root l pc u /\ direct root l u).
  { destruct From as [(_ & _ & Start & CS & Name & Control & Actual & Replay & Account & Spare & Backed & Roots & root & Anchor & Active)|
      [(_ & _ & Actual & Replay & Account & Bank & Map & Roots & Live & Start & Path) Empty]].
    2: { repeat first [assumption | split | intro]. }
    refine (conj _ (conj Actual (conj Replay (conj Account (conj _ (conj _ (conj Roots (conj _ (conj Start _))))))))).
    - now rewrite Name.
    - unfold balance. rewrite CS. cbn [flat_map]. now rewrite app_nil_r.
    - intros Buffered p H. apply Backed. unfold BufferedOrigin.lent in H. rewrite Buffered in H.
      destruct Anchor as (pl & addr & resume & _ & _ & _ & _ & [Test _] & _).
      exact (proj2 (PacketTransfer.physical_loan _ _ Test) H).
    - intro Has. elim Has. now rewrite Name.
    - exists root. split; [exact Anchor|]. split.
      { exact (running w md os a root l pc u Control (ex_intro (fun s => active_frame w md os a root s l u) _ Active) Start). }
      unfold direct,BufferedAccess.level. rewrite CS. split; [exact Name|].
      pose proof (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Active)).
      destruct Control as (_ & _ & _ & Exec). destruct (lf_at _) as [|b [pred|]|]; try lia. now elim (Exec b None). }
  destruct State as (Empty & Actual & Replay & Account & Bank & Backed & Roots & Live0 & Start & root & Anchor & Phase0 & Prior).
  refine (BufferedCallRow.call_body w md os a ge Exit mode Honest Built Unique Checks x c l pc u root nested Call Site Start _ Phase0
    (or_introl NoLoc) (or_introl Space) _ Stay).
  2: { intros next Path. exact (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry0
    (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Replay Path))). }
  destruct Anchor as (pl & addr & resume & Plan & Zero & Fresh & Child & Return & Lookup & NoCuts & Loan & Saved & Old & Meta & Links & Bytes).
  pose proof Return as (Test & (Pop & _ & SP & Floor & Thread & Lim & Head & _) & Address & _).
  assert (Buffered : BufferedOrigin.buffered c = true) by (unfold BufferedOrigin.buffered; now rewrite Test).
  assert (Ready : BufferedAccess.ready w md c).
  { exact (conj Buffered (conj Preserve (conj (conj Low (conj Apart (conj Pages
      (conj (BufferBody.arrays_at_entry _ _ _ Public) Upper)))) (conj (ex_intro _ K Parents) (or_intror (conj Label Public)))))). }
  assert (Setup : BufferedAccess.setup w md c root).
  { constructor; [exact Ready|split; [lia|exact (conj Floor (conj Thread (conj Lim (conj Head Loan))))]|].
    intros p H. apply Saved. unfold BufferedOrigin.lent in H. rewrite Buffered in H. exact (proj2 (PacketTransfer.physical_loan _ _ Test) H). }
  refine (conj Program (conj Setup (conj (ex_intro _ resume (conj Address Lookup)) (conj (Backed Buffered)
    (conj (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry0 Replay)) (conj Roots (conj Live0 (conj Bank _)))))))).
  - intros mid next p v Prefix Step Same Mem Nonempty _ Above Mapped At Phase New Live Budget Direct.
    refine (conj eq_refl (conj Nonempty (conj (suspend _ _ _ _ Program Parent Actual Prefix Step Same)
      (conj (suspend _ _ _ _ Program Parent Replay Prefix Step Same) (conj _ (conj Budget (conj Mapped
        (conj New (conj Live (conj At (ex_intro _ root (conj _ (conj Phase _))))))))))))).
    + now rewrite Mem.
    + exists pl,addr,resume. repeat first [assumption | split].
      intros p0 Range. rewrite Above by lia. now apply Bytes.
    + destruct Direct as (lf & pd & plan & ctx & Stack & Fn & Lower & Alloc & Fixed & Origin & Level).
      unfold direct. rewrite Stack. refine (DirectStack.push md edge c root lf pd _ _ plan ctx _ _ _ Lower Alloc Fixed _ Level).
      * now rewrite Fn.
      * split; [now rewrite Fn|exact Origin].
Qed.

Theorem call (mode : routing a) x site0 K ro words rc l pc u :
  honest w rt -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  program_ok md ge -> MissEntry.entry w md c K ro site0 ys words rc ->
  (forall i f pl ctx act, In (Item i f pl ctx act) (items md) -> (act = Entry \/ act = PrivateEntry) ->
    variadic_func f = false -> entry_ok f pl ctx = true) ->
  fam_call_for true md x = true -> BufferedCallRow.call_space md x = true -> site os md x l pc ->
  stays_on mode (emitted x) -> ConvertedCut.first E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge site0) ge (layout_of md)
    (cuts os md) (rep os md nested) c false l pc u.
Proof.
  intros H B U P R Checks Call Space Site Stay First.
  exact (push mode x site0 K ro words rc l pc u H B U P R Checks Call Space Site Stay (or_introl First)).
Qed.
End Call.
