(** The [[getter]] runs on the same machine whether we describe its
    caller by the packet or by the bytes it lent. We use the shorter
    loan for both helpers and restore the public call on return. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Checks Amd64AuditRegisters Amd64AuditTransfer
  Located Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectHelper SelectCold Amd64GetterCold
  SelectCrossEdge FunctionImage ImageViews FileCuts BufferedGetter.
From Backend Require ColdVisit ColdOrigin ImageCold BufferedOrigin PacketTransfer ImageOrigin BufferEntry PacketRoot.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma physical_lender c : ImageOrigin.lender (PacketTransfer.physical c) = PacketTransfer.physical c.
Proof. unfold ImageOrigin.lender. destruct (PacketRoot.adapter _); reflexivity. Qed.

Lemma protected w md c how : BufferedOrigin.source w md c how ->
  ColdOrigin.preservation_and_separation w md (PacketTransfer.physical c).
Proof.
  intro Src. assert (Facts : preservation w md c).
  { destruct how.
    - exact (ColdOrigin.source_preservation _ _ _ Src).
    - destruct Src as (_ & _ & _ & _ & R & _). exact R. }
  split.
  - destruct Facts. constructor; assumption.
  - rewrite physical_lender. intros x Priv Loan. apply (entry_private _ _ _ Facts x Priv).
    destruct Loan as [Low|Rest]; [left|now right].
    change (limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8 + 8*0) in Low. lia.
Qed.

Lemma retain w md c d l v K ro arr : call_machine c = call_machine d ->
  retained_on w md c l v K ro arr -> retained_on w md d l v K ro arr.
Proof.
  intros Same [Hist Lock Apart Heap Data Space Shadow Meta [Bytes Slots Sep Links Pins Rows] Hidden].
  constructor; try assumption; try (rewrite <- Same; assumption).
  constructor; try assumption; rewrite <- Same; assumption.
Qed.

Section Visit.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable D : footprint.
Variable i : id.
Variable c : function_call.
Variable j : id.
Let w := active_world V i D.
Let W := active_world V j D.
Let physical := PacketTransfer.physical c.

(** The getter can read the caller's packet but cannot claim incoming
    stack arguments. Both helpers use the same physical loan. *)
Definition visits p u (receive : machine -> Prop) (state : nat -> machine -> Prop) :=
  forall r v, state r v -> let B := files j in
  recognised (code B) r /\ progress files locate relocate j r v /\
  ((exists op suf args, nth_error (code B) r = Some (Ins op suf args)) \/
   (exists label, nth_error (code B) r = Some (Label (LSym label)) /\ state (S r) v)) /\
  (forall ir access, amd64_attempts (addr B) r v access -> owns BufferEntry.owned (rt B) (code B) c ir v access) /\
  (forall name, nth_error (code B) r = Some (ins0 "call" [plt name]) ->
    local_call (code B) (ins0 "call" [plt name]) = None /\
    foreign files locate relocate j (ins0 "call" [plt name]) v = None /\
    ImageCold.helper V D (PacketTransfer.physical c) j (reg64_at u RSI) name v) /\
  forall op suf args h a t, let line := Ins op suf args in
    nth_error (code B) r = Some line -> step files locate relocate j r h line v = Some (a,t) ->
    (exists k, a = next j k None /\ state k t) \/
    (a = next i (S p) (Some (back j i (S p) t)) /\ receive t) \/
    exists name why, line = ins0 "call" [plt name] /\ a = done (RuntimeStop name why) /\ ImageCold.stopped files V D j name v why.

(** Removing the parameter list changes neither the entry label nor
    the machine state from which the processor executes the call. *)
Lemma replay a b log k r v : call_label a = call_label b -> call_machine a = call_machine b ->
  reaches files locate relocate i a log k r v -> reaches files locate relocate i b log k r v.
Proof.
  intros Label Machine Run. induction Run.
  - rewrite Machine. apply begin_at. now rewrite <- Label.
  - eapply skip; eassumption.
  - eapply execute; eassumption.
Qed.

(** We run the cold path with the physical loan. On return we transfer
    the retained objects back to the caller that supplied the roots. *)
Theorem visit how n p u q receive : request files w c how i j n u receive ->
  nth_error (code (files i)) p = Some (ins0 "call" [plt (getter_symbol (name_text n))]) ->
  foreign files locate relocate i (ins0 "call" [plt (getter_symbol (name_text n))]) u = Some (j,q) ->
  (exists log, reaches files locate relocate i c log i p u /\ depth log O) ->
  built (files j) -> honest W (rt (files j)) -> getter_route files locate i j q n ->
  getter_return_pc files locate i p j -> pushable files i p u -> provider_row files w (at_file V j) i j n ->
  provider_sites files locate relocate W i physical j q p u ->
  exists state, visits p u receive state /\
    state q (push_address u (address_of (addr (files i)) (S p))).
Proof.
  intros (_ & Src & l & K & ro & arr & g & flag & Data & Import & Plain & Miss & Room & State & Roots & ->)
    Line Foreign (log & Run & Depth) Built Honest Route PC Push Row Sites.
  assert (Req : ImageCold.request_by files locate relocate V D i physical
    (BufferedOrigin.source w (program (files i)) c how) j q n p u l K ro arr g flag
    (cold_result files w i physical l K ro u g flag)).
  { split; [exact Line|]. split; [exact Foreign|]. split.
    - exists log. split; [exact (replay c physical _ _ _ _ eq_refl eq_refl Run)|exact Depth].
    - split; [exact Src|]. split; [exact Built|]. split; [exact Honest|]. split; [exact Route|].
      split; [exact PC|]. split; [exact Push|]. split; [exact Room|]. split; [exact Data|].
      split; [exact Import|]. split; [exact Row|]. split; [exact Plain|]. split; [exact Sites|].
      split; [exact Miss|]. split; [exact (retain _ _ c physical _ _ _ _ _ eq_refl State)|]. now split. }
  destruct (ColdVisit.visit_by files locate relocate V D i physical j p u q _ _ _ _ _ _ _ _ _
    (protected w _ c how) Req) as (state & Visit & Start).
  exists state. split; [|exact Start]. intros r v At.
  destruct (Visit r v At) as (Known & Progress & Next & Own & Help & Step).
  split; [exact Known|]. split; [exact Progress|]. split; [exact Next|]. split.
  - intros ir access Touch. destruct (Own ir access Touch) as [[Stack|[Thread|[Args|Other]]]|Read].
    + left. now left.
    + left. right. now left.
    + destruct Args as (_ & _ & k & InK & _). contradiction.
    + left. right. right. now right.
    + now right.
  - split; [exact Help|]. intros op suf args h a t L Line' Go.
    destruct (Step op suf args h a t Line' Go) as [Stay|[[Back Answer]|Stop]]; [now left| |exact (or_intror (or_intror Stop))].
    right. left. split; [exact Back|]. unfold cold_result, physical in Answer. rewrite physical_lender in Answer.
    destruct Answer as (Keep & Frame & Save & Lock & Pub & AX & DX & K' & ro' & arr' & Growth & Held & Rest).
    split; [exact Keep|]. split; [exact Frame|]. split; [exact Save|]. split; [exact Lock|].
    split; [exact Pub|]. split; [exact AX|]. split; [exact DX|]. exists K',ro',arr'.
    split; [exact Growth|]. split; [exact (retain _ _ physical c _ _ _ _ _ eq_refl Held)|exact Rest].
Qed.
End Visit.
