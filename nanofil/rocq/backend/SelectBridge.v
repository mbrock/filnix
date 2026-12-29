(** A pointer call reaches the public label even when a direct call
    would skip it. The public entry loads the first two stack words
    into the registers that the private entry expects. *)
From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditInterface
  Amd64AuditCompiler Amd64Survives Amd64File Located Gimso SelectRep SelectFile
  SelectDriver SelectInv SelectHomes SelectFragment SelectMoves SelectRouting Amd64LoopGuard.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition fifth := ins "mov" "q" [mem 8 "rsp"; reg "rsi"].
Definition sixth := ins "mov" "q" [mem 16 "rsp"; reg "rax"].

Lemma stack_moves ws : Forall (fun w => word_class w = W \/ word_class w = L) ws ->
  forall i acc, 0 <= i ->
  let '(ls,n,_) := bank_locations (map word_class ws) [] 0 i in
  i <= n /\ private_shim_acc ws ls acc = rev acc ++
    (if (i =? 0) && (0 <? n) then [fifth] else []) ++
    (if (i <=? 1) && (1 <? n) then [sixth] else []).
Proof.
  intro Types. induction Types as [|[k src] ws K Types IH]; intros i acc Pos.
  - cbn [map bank_locations private_shim_acc]. unfold rev'. rewrite <- rev_alt.
    destruct (Z.eqb_spec i 0), (Z.leb_spec i 1), (Z.ltb_spec 0 i), (Z.ltb_spec 1 i);
      try lia; now rewrite app_nil_r.
  - cbn [word_class] in K. assert (Int : float_class k = false) by (destruct K as [->| ->]; reflexivity).
    assert (Half : exists h, class_half k = Some h) by (destruct K as [->| ->]; eexists; reflexivity).
    specialize (IH (i+1)). cbn [map word_class bank_locations]. rewrite Int.
    destruct (bank_locations _ _ _ _) as [[ls n] nx]. cbn [private_shim_acc].
    destruct Half as [h H]. unfold private_reg at 1. cbn [word_class]. rewrite H.
    pose proof (proj1 (IH [] ltac:(lia))) as Bound. split; [lia|].
    rewrite (fun a => proj2 (IH a ltac:(lia))),rev_append_rev,rev_app_distr,rev_involutive,<- app_assoc.
    rewrite (proj2 (Z.ltb_lt 0 n) ltac:(lia)), (proj2 (Z.eqb_neq (i+1) 0) ltac:(lia)).
    destruct (Z.eqb_spec i 0) as [->|NZ]; [reflexivity|].
    rewrite (proj2 (Z.leb_gt (i+1) 1) ltac:(lia)), (proj2 (Z.ltb_lt 1 n) ltac:(lia)).
    destruct (Z.eqb_spec i 1) as [->|NE]; [reflexivity|].
    now rewrite (proj2 (Z.leb_gt i 1) ltac:(lia)).
Qed.

Lemma bank_moves ws : Forall (fun w => word_class w = W \/ word_class w = L) ws ->
  forall rs, let '(ls,n,_) := bank_locations (map word_class ws) rs 0 0 in
  private_shim_acc ws ls [] = (if 0 <? n then [fifth] else []) ++ (if 1 <? n then [sixth] else []).
Proof.
  intros Types rs. revert ws Types. induction rs as [|r rs IH]; intros ws Types.
  - pose proof (stack_moves ws Types 0 [] ltac:(lia)) as H.
    destruct (bank_locations _ _ _ _) as [[ls n] x]. exact (proj2 H).
  - destruct Types as [|[k src] ws K Types]; [reflexivity|].
    specialize (IH ws Types). cbn [word_class] in K.
    assert (Int : float_class k = false) by (destruct K as [->| ->]; reflexivity).
    cbn [map word_class bank_locations]. rewrite Int.
    destruct (bank_locations _ _ _ _) as [[ls n] x]. exact IH.
Qed.

Lemma shim_lines sy f pl rc : variadic_func f = false -> Abi.lower_function sy f = Some pl ->
  has_private_entry (entry_plan f pl) = true -> 0 < stack_words f ->
  Forall (fun p => In (fst p) [W;L;P]) (fn_params f) ->
  shim f pl rc = fifth :: (if 1 <? stack_words f then [sixth] else []) ++
    [label (private_label (cx_name (rc_cx rc)))].
Proof.
  intros Fixed Lower Private Positive Params.
  assert (Words : pl_incoming (entry_plan f pl) = Abi.fast_params (fn_params f)).
  { pose proof (lowered_words _ _ _ Lower) as E. unfold Abi.body_params in E. rewrite Fixed in E.
    unfold entry_plan,share_param_lowers. destruct (shared_flights _); exact E. }
  assert (Kinds : Forall (fun w => word_class w = W \/ word_class w = L) (Abi.fast_params (fn_params f))).
  { clear -Params. induction Params as [|[k src] ps K T IH]; [constructor|].
    cbn [fst In] in K. destruct K as [<-|[<-|[<-|[]]]]; constructor; [now left|exact IH|now right|exact IH|now right|].
    constructor; [now right|exact IH]. }
  unfold shim. rewrite Private,Words. unfold has_private_entry in Private.
  apply andb_true_iff in Private as [_ Ret]. destruct (pl_return _) eqn:R; [|discriminate].
  pose proof (bank_moves _ Kinds (form_short_regs Registers)) as Moves.
  unfold stack_words,typed_locations in Positive |- *. destruct (bank_locations _ _ _ _) as [[ls n] x].
  cbn [fst snd] in Positive |- *. now rewrite Moves,(proj2 (Z.ltb_lt 0 n) Positive).
Qed.

(** The outgoing packet belongs to the outer call's stack. The
    incoming argument slots of that call lie above its return address
    and cannot justify either load here. *)
Section Loads.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Lemma load u d r name : (d = 8 /\ r = RSI /\ name = "rsi") \/ (d = 16 /\ r = RAX /\ name = "rax") ->
  (limit (call_machine c) - stack_slack <= stack u+d /\ stack u+d+8 <= stack (call_machine c)) ->
  accessible S64 (stack u+d) u = true ->
  moves a c lo l u [ins "mov" "q" [mem d "rsp"; reg name]]
    (set_reg S64 r (read_at S64 (bytes u) (stack u+d)) u).
Proof.
  intros Case Bounds Mapped.
  assert (Addr : effective_address (mkAddress RSP d) u = stack u + d).
  { unfold effective_address. cbn [address_base address_displacement]. apply wrap_small.
    pose proof (get_reg_range S64 RSP u). pose proof (get_reg_range S64 RSP (call_machine c)).
    unfold stack in *. destruct Case as [[-> _]|[-> _]]; lia. }
  apply decoded_move with (i:=ILoad S64 (mkAddress RSP d) r); [now left| | |].
  - destruct Case as [(-> & -> & ->)|(-> & -> & ->)]; reflexivity.
  - intros p n req T. injection T as <- <- <-. rewrite Addr.
    change (FileCall.owned c (lc_mem l) u (stack u+d) 8 Read).
    left. repeat split; lia.
  - intro h. cbn [Amd64Step.step]. now rewrite Addr,Mapped.
Qed.
End Loads.

(** The load instructions cannot leave the file. The private label
    ends the segment before the prologue pushes the frame pointer. *)
Section Run.
Context {rt code} {a : addresses rt code} (mode : routing a) {E : OpenIR.effect}
  (result : FileCall.exit_contract) (ge : genv) (lo : layout) (cut : nat -> bool)
  (inv : function_call -> lconfig -> nat -> machine -> Prop) (c : function_call) (l : lconfig).
Let run := run_by mode (OutsideStep:=E) FileCall.owned result ge lo cut inv c.

Lemma one pc args u v : nth_error code pc = Some (ins "mov" "q" args) ->
  moves a c lo l u [ins "mov" "q" args] v -> cut (S pc) = false ->
  run false l (S pc) v -> run false l pc u.
Proof.
  intros At (op & suf & xs & Line & Permit & Step) Next End. injection Line as <- <- <-.
  eapply routed_line; [exact At|apply ordinary_here; discriminate|exact Permit|].
  intro h. rewrite Step,Next. exists l. split; [apply rt_refl|exact End].
Qed.

Lemma execute pc u last n name :
  let lines := fifth :: (if 1 <? n then [sixth] else []) ++ [label name] in
  let v := set_reg S64 RSI (read_at S64 (bytes u) (stack u+8)) u in
  let t := if 1 <? n then set_reg S64 RAX (read_at S64 (bytes u) (stack u+16)) v else v in
  (forall d, d = 8 \/ (d = 16 /\ 1 < n) ->
    (limit (call_machine c) - stack_slack <= stack u+d /\ stack u+d+8 <= stack (call_machine c)) /\
    accessible S64 (stack u+d) u = true) ->
  placed_at code pc lines -> (pc + List.length lines)%nat = last ->
  (forall j, (pc < j < last)%nat -> cut j = false) ->
  cut last = true -> inv c l last t -> run false l pc u.
Proof.
  intros lines v t Slots Here Size Quiet End State.
  destruct (Slots 8 (or_introl eq_refl)) as [B M].
  pose proof (Here 0%nat _ eq_refl) as First. rewrite Nat.add_0_r in First.
  eapply one; [exact First|exact (load a c lo l u 8 RSI "rsi" ltac:(left; auto) B M)| |].
  { apply Quiet. unfold lines in Size. destruct (1 <? n); cbn [app List.length] in Size; lia. }
  unfold lines in Here,Size. unfold t in State. destruct (1 <? n) eqn:More; cbn [List.length app] in Size.
  - destruct (Slots 16 (or_intror (conj eq_refl (proj1 (Z.ltb_lt 1 n) More)))) as [B' M'].
    pose proof (Here 1%nat _ eq_refl) as Second. rewrite Nat.add_1_r in Second.
    pose proof (load a c lo l v 16 RAX "rax" ltac:(right; auto)) as Move.
    assert (SP : stack v = stack u) by (unfold stack,v; now rewrite get_set_reg_other by discriminate).
    rewrite SP in Move. eapply one; [exact Second|exact (Move B' M')|apply Quiet; lia|].
    pose proof (Here 2%nat _ eq_refl) as Label. replace (pc+2)%nat with (S (S pc)) in Label by lia.
    eapply routed_skip; [exact Label|]. replace (S (S (S pc))) with last by lia.
    rewrite End. apply as_tree. now apply SelectRun.leaf.
  - pose proof (Here 1%nat _ eq_refl) as Label. rewrite Nat.add_1_r in Label.
    eapply routed_skip; [exact Label|]. replace (S (S pc)) with last by lia.
    rewrite End. apply as_tree. now apply SelectRun.leaf.
Qed.
End Run.
