(** The machine records transfers without naming the rule behind them.
    We show which explanations of the same transfer can coexist, even
    when earlier calls used different entry conventions. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File Amd64ProcedureLoop Gimso
  SelectTerms SelectRep SelectRuntime SelectContext SelectImport SelectCrossEdge SelectIndirectLink FunctionImage ImageViews.
From Backend Require LinkedIR BufferEntry Abi Plan BufferedOrigin BufferedEvent FastEvent GenericMiss Refusal ImageExtended
  PacketRoot SelectLibrary AdapterLabel.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Lemma map_option_length {A B} (f : A -> option B) l r : Semantics.map_option f l = Some r -> List.length r = List.length l.
Proof.
  revert r. induction l as [|a l IH]; intros r H; cbn [Semantics.map_option] in H.
  - injection H as <-. reflexivity.
  - destruct (f a); [|discriminate]. destruct (Semantics.map_option f l) as [t|]; [|discriminate].
    injection H as <-. cbn [List.length]. now rewrite (IH t eq_refl).
Qed.

Section Sep.
Context {count:nat} (files : Fin.t count -> file) (locate : Z -> option (Fin.t count * nat))
  (units : Fin.t count -> nat) (relocate : Fin.t count -> string -> option Z)
  (V : @ImageViews.views count) (L : LinkedIR.links) (start : Fin.t count) (first : function_call).
Local Abbreviation E := (ImageExtended.explains_extended_roots (extra:=extra) files locate units relocate V L start first).
Local Abbreviation entered := (GenericMiss.generic_entry_roots files locate relocate V L extra).
Local Abbreviation miss := (GenericMiss.miss_roots files locate relocate V L extra).
Local Abbreviation refused := (Refusal.refused_roots files locate relocate V L extra).
Local Abbreviation fast := (FastEvent.fast_roots (extra:=extra) files locate relocate V L).
Local Abbreviation outgoing := (BufferedEvent.buffered_call_roots (extra:=extra) files locate units V L).

Ltac clash Line At := let Bad := fresh "Bad" in
  pose proof (eq_trans (eq_sym Line) At) as Bad; cbv in Bad; discriminate Bad.

Lemma fast_lines i p u j q D o how D' c r : fast i p u j q D o how D' c r ->
  nth_error (code (files i)) p = Some fast_line /\
  forall out, nth_error (code (files i)) (S p) <> Some (ins0 "jmp" [sym out]).
Proof.
  intro Xf. destruct Xf as [i D origin how p u j q s b xs ys m F thread D' A B w k c Route Ask].
  destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Off & Next & _).
  destruct Off as (_ & _ & _ & _ & Line & _). split; [exact Line|]. exact (FastEvent.guard_no_jump _ _ _ Next).
Qed.
Lemma outgoing_not_packet i p u j q D o how D' c r D2 o2 h2 D2' raw site cfg F :
  outgoing i p u j q D o how D' c r -> entered i p u j q D2 o2 h2 D2' raw site cfg F -> False.
Proof.
  intros Out [At [Away _]]. inversion Out; subst; cbn zeta in *.
  - match goal with H : BufferedOrigin.direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (_ & _ & _ & _ & _ & _ & Line & _) end. clash Line At.
  - match goal with H : BufferedOrigin.ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & Line & _) end. clash Line At.
  - match goal with H : BufferedOrigin.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, R : generic_route _ _ _ _ _ _ |- _ =>
      destruct H as (Row & Fast & _ & Pin & _); destruct R as (_ & _ & _ & Label & Pc);
      exact (Away _ _ Row Pin Fast Label Pc) end.
Qed.

Lemma outgoing_not_fast i p u j q D o how D' c r : outgoing i p u j q D o how D' c r ->
  nth_error (code (files i)) p = Some fast_line ->
  (forall out, nth_error (code (files i)) (S p) <> Some (ins0 "jmp" [sym out])) -> False.
Proof.
  intros Out At Next. inversion Out; subst; cbn zeta in *.
    + match goal with H : BufferedOrigin.direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct H as (_ & _ & _ & _ & _ & _ & Line & _) end. clash Line At.
    + match goal with H : BufferedOrigin.ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct H as (_ & _ & (out & Jump) & _); exact (Next out Jump) end.
    + match goal with H : BufferedOrigin.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct H as (_ & _ & _ & _ & _ & _ & _ & Line & _) end. clash Line At.
Qed.

(** A packet may reach the body or stop at the argument check. Either
    way, the same instruction cannot also be a named call. *)
Theorem packet_alone i p u j q D o h D' raw site cfg F : entered i p u j q D o h D' raw site cfg F ->
  forall log rest z caller d req how, E (into i p u j q :: log) rest z caller d req how ->
  (exists D1 o1 h1 D1' r1, miss i p u j q D1 o1 h1 D1' req how r1 /\ z = j /\ caller = j) \/
  (exists D1 o1 h1 r1, refused i p u j q D1 o1 h1 r1 /\ z = j /\ caller = i).
Proof.
  intros Pk log rest z caller d req how X. pose proof Pk as [At [Away _]]. inversion X; subst; cbn zeta in *.
  - exfalso. match goal with H : direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (_ & _ & _ & _ & _ & _ & Line & _) end. clash Line At.
  - exfalso. match goal with H : ask _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as [(_ & Line & _) _] end. clash Line At.
  - exfalso. match goal with H : SelectLibrary.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _,
                    R : generic_route _ _ _ _ _ _ |- _ =>
      destruct H as (Row & Fast & _ & Pin & _); destruct R as (_ & _ & _ & Label & Pc);
      exact (Away _ _ Row Pin Fast Label Pc) end.
  - exfalso. match goal with H : nth_error _ _ = Some ?l, G : helper_form ?l = _ |- _ =>
      pose proof (eq_trans (eq_sym H) At) as Bad; injection Bad as ->; discriminate G end.
  - exfalso. match goal with H : @FastEvent.fast_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (fast_lines _ _ _ _ _ _ _ _ _ _ _ H) as [Line _] end. clash Line At.
  - left. eauto 10.
  - right. eauto 8.
  - exfalso. eapply outgoing_not_packet; eassumption.
  - exfalso. match goal with H : nth_error _ _ = Some (ins0 _ [plt _]) |- _ => rewrite H in At; discriminate At end.
  - contradiction.
Qed.

Theorem miss_or_refused i p u j q D o how D' c bound r E0 a from reply : built (files j) ->
  miss i p u j q D o how D' c bound r -> refused i p u j q E0 a from reply -> False.
Proof. apply Refusal.separate. Qed.

(** The emitted label fixes the function. The size in RDX fixes the
    number of words, even when two IR accounts use different names. *)
Theorem same_callee i p u j q D1 o1 h1 D1' c1 b1 r1 D2 o2 h2 D2' c2 b2 r2 : built (files j) ->
  miss i p u j q D1 o1 h1 D1' c1 b1 r1 -> miss i p u j q D2 o2 h2 D2' c2 b2 r2 ->
  call_function c1 = call_function c2 /\ call_label c1 = call_label c2 /\ call_machine c1 = call_machine c2 /\
  exists ys1 xs1 ys2 xs2, b1 = BufferedOrigin.packet ys1 xs1 /\ b2 = BufferedOrigin.packet ys2 xs2 /\
    List.length xs1 = List.length xs2.
Proof.
  intros Good (raw1 & site1 & cfg1 & F1 & ys1 & words1 & fr1 & First & _ & -> & -> & _)
    (raw2 & site2 & cfg2 & F2 & ys2 & words2 & fr2 & Second & _ & -> & -> & _).
  destruct First as (_ & _ & _ & _ & _ & xs1 & f1 & sy1 & sg1 & th1 & _ & _ & _ & _ & Args1 & _ & _ & _ & _ & _ & _ & _ &
    _ & Find1 & _ & _ & Label1 & Pc1 & -> & _ & _ & _ & Enter1 & _).
  destruct Second as (_ & _ & _ & _ & _ & xs2 & f2 & sy2 & sg2 & th2 & _ & _ & _ & _ & Args2 & _ & _ & _ & _ & _ & _ & _ &
    _ & Find2 & _ & _ & Label2 & Pc2 & -> & _ & _ & _ & Enter2 & _).
  pose proof (AdapterLabel.same _ _ _ _ _ _ _ _ Good Find1 Find2 Label1 Label2 Pc1 Pc2) as Eq. subst f2.
  rewrite Label1 in Label2. injection Label2 as <-.
  cbn [BufferedOrigin.with_arguments call_function call_label call_machine call_arguments].
  repeat (split; [reflexivity|]). exists ys1,xs1,ys2,xs2. repeat (split; [reflexivity|]).
  destruct Enter1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rdx1 & _).
  destruct Enter2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rdx2 & _).
  cbn [call_machine] in Rdx1,Rdx2. rewrite Rdx1 in Rdx2. unfold buffer_args in Rdx2. rewrite !length_map in Rdx2.
  apply map_option_length in Args1. apply map_option_length in Args2. lia.
Qed.

Theorem fast_alone i p u j q D o h D' c r : fast i p u j q D o h D' c r ->
  forall log rest z caller d req how, E (into i p u j q :: log) rest z caller d req how ->
  how = BufferedOrigin.ordinary /\ exists D1 o1 h1 D1' r1, fast i p u j q D1 o1 h1 D1' req r1.
Proof.
  intros Xf log rest z caller d req how X. destruct (fast_lines _ _ _ _ _ _ _ _ _ _ _ Xf) as [At Next].
  clear Xf. inversion X; subst; cbn zeta in *.
  - exfalso. match goal with H : direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (_ & _ & _ & _ & _ & _ & Line & _) end. clash Line At.
  - exfalso. match goal with H : ask _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as [[_ [_ [[out Jump] _]]] _]; exact (Next out Jump) end.
  - exfalso. match goal with H : SelectLibrary.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (_ & _ & _ & _ & _ & _ & _ & Line & _) end. clash Line At.
  - exfalso. match goal with H : nth_error _ _ = Some ?l, G : helper_form ?l = _ |- _ =>
      pose proof (eq_trans (eq_sym H) At) as Bad; injection Bad as ->; discriminate G end.
  - split; [reflexivity|]. eauto 8.
  - exfalso. match goal with H : GenericMiss.miss_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (raw & s & cfg & F & ys & ws & fr & [Line _] & _) end. clash Line At.
  - exfalso. match goal with H : Refusal.refused_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (d0 & raw & s & cfg & F & [Line _] & _) end. clash Line At.
  - exfalso. eapply outgoing_not_fast; eassumption.
  - exfalso. match goal with H : nth_error _ _ = Some (ins0 _ [plt _]) |- _ => rewrite H in At; discriminate At end.
  - contradiction.
Qed.
Import BufferedEvent.

(** The log records each target address. Reading its preceding label
    recovers the entry convention of each suspended caller. Getter
    visits and refusals keep the caller in its original file. *)
Lemma labels_by log rest i caller D c how : E log rest i caller D c how ->
  exists x, stack_of files first log = x :: map (fun f => mark (parent (fst f))) rest /\ (i = caller -> x = mark c).
Proof.
  induction 1; cbn zeta in *.
  { exists (mark first). auto. }
  all: destruct IHexplains_with as (x & Eq & Head); cbn [stack_of]; rewrite Eq.
  - rewrite (Head eq_refl). eexists. split; [reflexivity|]. intros _. apply label_at.
    match goal with R : direct_route _ _ _ _ _ _ |- _ => exact (proj2 (proj2 R)) end.
  - rewrite (Head eq_refl). eexists. split; [reflexivity|]. intros _. apply label_at. assumption.
  - rewrite (Head eq_refl). eexists. split; [reflexivity|]. intros _. apply label_at.
    match goal with R : generic_route _ _ _ _ _ _ |- _ => exact (proj2 (proj2 (proj2 (proj2 R)))) end.
  - rewrite (Head eq_refl). eexists. split; [reflexivity|]. intro Same. contradict Same.
    match goal with R : getter_route _ _ _ _ _ _ |- _ => exact (not_eq_sym (proj1 R)) end.
  - exists (mark (parent frame)). now split.
  - rewrite (Head eq_refl). eexists. split; [reflexivity|]. intros _. apply label_at.
    exact (proj1 (proj2 (FastEvent.grounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0))).
  - rewrite (Head eq_refl). eexists. split; [reflexivity|]. intros _. apply label_at.
    exact (proj1 (proj2 (GenericMiss.grounded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H0))).
  - rewrite (Head eq_refl). eexists. split; [reflexivity|]. intros Same.
    destruct H0 as (d & raw & s & cfg & F & (_ & _ & Away & _) & _).
    unfold foreign in Away. destruct (destination _ _ _ _ _ _) as [[z t]|]; [|discriminate].
    destruct (Fin.eq_dec i z); congruence.
  - rewrite (Head eq_refl). eexists. split; [reflexivity|]. intros _. apply label_at.
    destruct H0; [|assumption|].
    + match goal with R : direct_route _ _ _ _ _ _ |- _ => exact (proj2 (proj2 R)) end.
    + match goal with R : generic_route _ _ _ _ _ _ |- _ => exact (proj2 (proj2 (proj2 (proj2 R)))) end.
  - rewrite (Head eq_refl). eexists. split; [reflexivity|]. intro Same. contradict Same.
    match goal with R : getter_route _ _ _ _ _ _ |- _ => exact (not_eq_sym (proj1 R)) end.
  - contradiction.
Qed.
Lemma different log before i D origin rest D' other w md how next : E log before i i D origin how ->
  BufferedOrigin.buffered origin = true -> E log rest i i D' other next -> ready w md other -> False.
Proof.
  intros A Adapter B R. destruct (labels_by _ _ _ _ _ _ _ A) as (a & H & P).
  destruct (labels_by _ _ _ _ _ _ _ B) as (b & G & Q). specialize (P eq_refl). specialize (Q eq_refl).
  rewrite H in G. injection G as Same _. apply (separated _ _ _ _ Adapter R). unfold mark in *. congruence.
Qed.

(** When the caller entered through a buffer, no ordinary fixed caller
    can account for the same named call. We compare the entry labels
    before the push and then exclude the two indirect instructions. *)
Theorem buffered_alone log before i p u j q D o how D' c r :
  E log before i i D o how -> outgoing i p u j q D o how D' c r ->
  forall rest z caller d req mode, E (into i p u j q :: log) rest z caller d req mode ->
  mode = BufferedOrigin.ordinary /\ exists d0 o0 h0 reply, outgoing i p u j q d0 o0 h0 d req reply.
Proof.
  intros Prev Out rest z caller d req mode Next.
  assert (A : BufferedOrigin.buffered o = true) by (inversion Out; assumption).
  inversion Next; subst; cbn zeta in *.
  - exfalso. match goal with H : direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & R & _) & _) end.
    eapply different; [exact Prev|exact A|eassumption|exact R].
  - exfalso. match goal with H : ask _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & R & _) _] end.
    eapply different; [exact Prev|exact A|eassumption|exact R].
  - exfalso. match goal with H : SelectLibrary.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & R & _) & _) end.
    eapply different; [exact Prev|exact A|eassumption|exact R].
  - exfalso. inversion Out; subst; cbn zeta in *.
    all: match goal with
    | H : BufferedOrigin.direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct H as (_ & _ & _ & _ & _ & (sig & _ & -> & _) & Line & _)
    | H : BufferedOrigin.ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & Line & _)
    | H : BufferedOrigin.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct H as (_ & _ & _ & _ & _ & _ & _ & Line & _) end.
    all: match goal with H : nth_error _ _ = Some ?l, G : helper_form ?l = _ |- _ =>
      pose proof (eq_trans (eq_sym H) Line) as Bad; injection Bad as ->; discriminate G end.
  - exfalso. match goal with H : @FastEvent.fast_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (fast_lines _ _ _ _ _ _ _ _ _ _ _ H) as [At No] end.
    eapply outgoing_not_fast; eassumption.
  - exfalso. match goal with H : GenericMiss.miss_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (raw & s & cfg & F & ys & ws & fr & Pk & _) end. eapply outgoing_not_packet; eassumption.
  - exfalso. match goal with H : Refusal.refused_roots _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      destruct H as (d0 & raw & s & cfg & F & Pk & _) end. eapply outgoing_not_packet; eassumption.
  - split; [reflexivity|]. eauto 8.
  - exfalso. inversion Out; subst; cbn zeta in *.
    all: match goal with
    | H : BufferedOrigin.direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct H as (_ & _ & _ & _ & _ & (sig & _ & -> & _) & Line & _)
    | H : BufferedOrigin.ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct H as (_ & Line & _)
    | H : BufferedOrigin.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
        destruct H as (_ & _ & _ & _ & _ & _ & _ & Line & _) end.
    all: match goal with H : nth_error _ _ = Some (ins0 _ [plt _]) |- _ =>
      pose proof (eq_trans (eq_sym H) Line) as Bad; discriminate Bad end.
  - contradiction.
Qed.
End Sep.
End PrivateRoots.
