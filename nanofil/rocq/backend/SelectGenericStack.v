(** The adapter must leave the caller's stack intact. We show that
    both return addresses and the saved value of RBX fit below the
    lowest slot the caller uses. *)

From Stdlib Require Import String List ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64ProcedureLoop Amd64AllocatedHome Amd64File Gimso SelectRep SelectStack
  SelectPacket SelectStubFrame SelectGenericSetup SelectGenericEntry SelectCall SelectOutgoing
  SelectWire SelectInstall SelectHomes SelectEntry SelectGenericRead Amd64AuditWorld.
From Backend Require SelectTransmit SelectRetained SelectGenericWords SelectReservation.
Import ListNotations.
Local Open Scope Z_scope.

Lemma before_loads c s u v b args addr need h :
  let outer := call_machine c in let adapter := push_address v addr in
  let t := ready_bank c adapter need h in
  prepared s u v b args -> tls s = tls outer -> 24 <= stack u ->
  mapped t = mapped u /\ stack t = stack u - 16 /\ tls t = tls s /\
  (forall x, (x < stack t \/ stack u <= x) -> ~ cc s x -> bytes t x = bytes u x) /\
  get_reg S64 RBP t = get_reg S64 RBP u /\ get_reg S64 RBX t = tls s /\
  read_at S64 (bytes t) (stack t) = get_reg S64 RBX u /\
  read_at S64 (bytes t) (stack t+8) = wrap S64 addr /\
  (forall r, In r callee_saved_hregs -> r <> HRbx -> get_reg S64 (home_register r) t = get_reg S64 (home_register r) u).
Proof.
  intros outer adapter t [Map [Thread [_ [_ [Bytes Reg]]]]] TLS Low.
  assert (SP : stack v = stack u) by (apply Reg; now left).
  assert (Top : stack adapter = stack u - 8) by (unfold adapter; rewrite pushed_stack; lia).
  pose proof (get_reg_range S64 RSP u) as Range. fold (stack u) in Range.
  assert (Stack : stack t = stack u - 16).
  { change (wrap S64 (wrap S64 (stack adapter - 8)) = stack u - 16).
    rewrite wrap_wrap,Top,wrap_small; [ring|lia]. }
  assert (Image : bytes t = write_at S64 (write_at S64 (bytes v) (stack u-8) addr) (stack u-16) (get_reg S64 RBX u)).
  { change (bytes t) with
      (write_at S64 (bytes adapter) (stack adapter-8) (get_reg S64 RBX v)).
    rewrite Top,Reg by (cbn; auto). replace (stack u-8-8) with (stack u-16) by ring.
    unfold adapter,push_address. cbn [bytes set_reg set_bytes]. rewrite SP,wrap_small; [reflexivity|lia]. }
  split; [exact Map|]. split; [exact Stack|]. split.
  - exact Thread.
  - split.
    + intros x Away Other. rewrite Image. unfold write_at. rewrite !write_bytes_outside by (cbn; lia). now apply Bytes.
    + split; [apply (Reg RBP); cbn; auto|]. split.
      * unfold t,ready_bank. rewrite get_set_reg_same by reflexivity.
        rewrite TLS. apply wrap_small,get_reg_range.
      * rewrite Image,Stack. rewrite read_write_at_same. split; [apply wrap_small,get_reg_range|]. split.
        -- rewrite read_write_at_apart by (cbn; lia). replace (stack u-16+8) with (stack u-8) by ring.
           apply read_write_at_same.
        -- intros r Hr Ne.
           destruct r; cbn in Hr; try contradiction; try (intuition discriminate);
             apply Reg; cbn; auto 8.
Qed.

(** The frame chain records a push as the last operation at entry.
    We model the shim's two loads before that push. Both loads read
    above the return address, so they give the same register values
    as the actual loads after the push. *)
Definition preload md g u :=
  if (0 <? stack_words g) && direct_mode md g then
    let v := set_reg S64 RSI (read_at S64 (bytes u) (stack u)) u in
    if 1 <? stack_words g then set_reg S64 RAX (read_at S64 (bytes u) (stack u+8)) v else v
  else u.

Lemma preload_fields md g u : bytes (preload md g u) = bytes u /\ mapped (preload md g u) = mapped u /\
  forall r, r <> RSI -> r <> RAX -> get_reg S64 r (preload md g u) = get_reg S64 r u.
Proof.
  unfold preload. destruct (_ && _)%bool; [destruct (1 <? stack_words g)|].
  all: split; [reflexivity|]; split; [reflexivity|]; intros r A B; now rewrite ?get_set_reg_other by assumption.
Qed.

Lemma before_body md g c s u v b args addr need h zs t :
  let adapter := push_address v addr in let a := ready_bank c adapter need h in
  let pop := stack_bytes (stack_words g) in let out := preload md g (place bank zs t) in
  prepared s u v b args -> tls s = tls (call_machine c) -> 24 <= stack u -> installed a t pop zs ->
  mapped out = mapped u /\ stack out + pop = stack u - 16 /\ tls out = tls s /\
  (forall x, (x < stack out \/ stack u <= x) -> ~ cc s x -> bytes out x = bytes u x) /\
  get_reg S64 RBP out = get_reg S64 RBP u /\ get_reg S64 RBX out = tls s /\
  read_at S64 (bytes out) (stack out+pop) = get_reg S64 RBX u /\
  read_at S64 (bytes out) (stack out+pop+8) = wrap S64 addr /\
  (forall r, In r callee_saved_hregs -> r <> HRbx -> get_reg S64 (home_register r) out = get_reg S64 (home_register r) u).
Proof.
  intros adapter a pop out Prep TLS Low (Room & _ & Pos & Map & Keep & Same & _).
  destruct (before_loads c s u v b args addr need h Prep TLS Low) as (M & SP & Thread & B & BP & BX & Saved & Addr & Reg).
  fold adapter a in M,SP,Thread,B,BP,BX,Saved,Addr,Reg.
  destruct (preload_fields md g (place bank zs t)) as (Bytes & Pages & Other). fold out in Bytes,Pages,Other.
  destruct (placed t bank zs (incl_refl _)) as (Image & Maps & Lanes).
  assert (Stack : stack out = stack t) by (unfold stack; rewrite Other,Lanes by (cbn; intuition discriminate); reflexivity).
  assert (Above : forall d, stack a <= d -> read_at S64 (bytes out) d = read_at S64 (bytes a) d).
  { intros d D. rewrite Bytes,Image. apply read_at_agree. intros; apply Same; lia. }
  split; [congruence|]. split; [lia|]. split.
  - unfold tls at 1. rewrite Other,Lanes,Keep by (cbn; intuition discriminate). exact Thread.
  - split; [intros x X C; rewrite Bytes,Image,Same by lia; apply B; auto; lia|].
    split; [rewrite Other,Lanes,Keep by (cbn; intuition discriminate); exact BP|].
    split; [rewrite Other,Lanes,Keep by (cbn; intuition discriminate); exact BX|].
    replace (stack out+pop) with (stack a) by lia. rewrite !Above by lia.
    split; [exact Saved|]. split; [exact Addr|]. intros r R Ne.
    rewrite Other,Lanes,Keep by (destruct r; cbn in R |- *; intuition discriminate). now apply Reg.
Qed.

Lemma stack_packet md g s v zs u addr :
  let t := place bank zs u in let entry := push_address (preload md g t) addr in
  Forall2 (SelectGenericWords.fetch s v) (SelectGenericWords.params 0 (fn_params g)) zs ->
  stack_values u (stack u) (skipn 4 zs) -> 8 <= stack (preload md g t) ->
  overflow_words (direct_mode md g) entry (skipn 4 zs) /\
  (forall r, In r bank -> get_reg S64 (snd r) entry = get_reg S64 (snd r) t).
Proof.
  intros t entry Fetch Values Low.
  assert (Count : stack_words g = Z.of_nat (length (skipn 4 zs))).
  { set (ws := SelectGenericWords.params 0 (fn_params g)) in *.
    assert (Int : Forall (fun k => float_class k = false) (map word_class ws)).
    { clear -Fetch. induction Fetch as [|op z xs zs (_ & _ & _ & K & _) Tail IH]; constructor; [destruct K as [->| ->]; reflexivity|exact IH]. }
    pose proof (SelectReservation.integer_locations _ (form_short_regs Registers) 0 Int) as L.
    unfold stack_words,typed_locations. rewrite (SelectGenericWords.classes _ 0). fold ws.
    destruct (bank_locations _ _ _ _) as [[ls n] nx]. cbn [snd fst].
    rewrite length_map,(Forall2_length Fetch) in L. rewrite length_skipn. exact (proj1 L). }
  destruct (placed u bank zs (incl_refl _)) as (B & M & G). fold t in B,G.
  assert (Stack : stack t = stack u) by (apply G; cbn; intuition discriminate).
  destruct (preload_fields md g t) as (Bytes & _ & Reg).
  assert (P : stack (preload md g t) = stack t) by (apply Reg; discriminate).
  assert (Top : stack entry+8 = stack t) by (unfold entry; rewrite pushed_stack; lia).
  assert (Words : stack_values entry (stack t) (skipn 4 zs)).
  { eapply SelectTransmit.stack_equal with (u:=u); [|now rewrite Stack].
    intros x X. unfold entry,push_address. cbn [bytes set_reg set_bytes]. rewrite Bytes,B,P.
    rewrite wrap_small by (pose proof (get_reg_range S64 RSP t); fold (stack t) in *; lia).
    apply write_bytes_outside. right. change (stack t - 8 + 8 <= x). lia. }
  split.
  2: { intros r R. unfold entry,push_address. rewrite get_set_reg_other by (destruct R as [<-|[<-|[<-|[<-|[]]]]]; discriminate).
       apply Reg; destruct R as [<-|[<-|[<-|[<-|[]]]]]; discriminate. }
  unfold overflow_words. destruct (direct_mode md g) eqn:Mode; [|now rewrite Top].
  rewrite <- Stack in Values. assert (Copy : stack_values t (stack t) (skipn 4 zs)).
  { eapply SelectTransmit.stack_equal; [intros; now rewrite B|exact Values]. }
  replace (stack entry+24) with (stack t+8+8) by lia. unfold entry,preload in Words |- *. rewrite Mode,Count in Words |- *.
  destruct (skipn 4 zs) as [|x [|y rest]]; [now split| |].
  - split; [split; [|exact I]|exact I]. change (wrap S64 (wrap S64 (read_at S64 (bytes t) (stack t))) = x).
    rewrite wrap_wrap,wrap_small by apply read_at_range. exact (proj1 Copy).
  - split; [split|exact (proj2 (proj2 Words))].
    all: assert (N : (1 <? Z.of_nat (length (x :: y :: rest))) = true) by (apply Z.ltb_lt; rewrite !length_cons; lia).
    all: assert (M0 : (0 <? Z.of_nat (length (x :: y :: rest))) = true) by (apply Z.ltb_lt; rewrite !length_cons; lia).
    all: rewrite M0,N.
    + change (wrap S64 (wrap S64 (read_at S64 (bytes t) (stack t))) = x).
      rewrite wrap_wrap,wrap_small by apply read_at_range. exact (proj1 Copy).
    + change (wrap S64 (wrap S64 (read_at S64 (bytes t) (stack t+8))) = y).
      rewrite wrap_wrap,wrap_small by apply read_at_range. exact (proj1 (proj2 Copy)).
Qed.

Lemma paired_packet md g c v R ys zs u addr :
  let t := preload md g (place bank zs u) in let entry := push_address t addr in
  receipt c R v (fn_params g) ys zs u -> stack_values u (stack u) (skipn 4 zs) -> 8 <= stack t ->
  (forall n k, In (k,n) (fn_params g) -> In (P,n) (fn_params g) -> k = P) ->
  forall world, initial world = entry -> paired_at world R (fn_params g) [] (direct_args md g) (bindings g ys).
Proof.
  intros t entry [[Given Fetch]|[-> (p & d & z & lw & cap & bits & Shape & -> & Data & Low & Root & Lane)]]
    Values Bound Unique world Init.
  - destruct (stack_packet md g (call_machine c) v zs u addr Fetch Values Bound) as [Overflow Lanes].
    eapply SelectGenericWords.received; [exact Given|exact Fetch|now rewrite Init|exact Unique|].
    intros r At. rewrite Init. apply Lanes. rewrite <- (firstn_skipn (length zs) bank). apply in_or_app. now left.
  - assert (E : initial world = push_address u addr).
    { rewrite Init. unfold entry,t,preload,stack_words. rewrite Shape. reflexivity. }
    unfold direct_args,inputs,bindings. rewrite Shape in Unique |- *.
    destruct (direct_mode md g).
    all: change (paired_at world R [(P,p);(Double,d)] []
      (Term.put d (Integer Double (LocXmm (xmm_reg 0))) (Term.put p (Pointer (LocReg "d"%string) (LocReg "c"%string)) []))
      (Term.put d (WInt bits) (Term.put p (WPtr (mkPtr z cap)) []))).
    all: eapply paired_next with (k:=Double); [eapply paired_next with (k:=P); [now intros n|]|].
    all: try (split; [now left|]; split; [unfold incoming,root_word; rewrite E; exact (f_equal (@Some Z) Data)|
      exists lw; split; [unfold incoming,root_word; rewrite E; exact (f_equal (@Some Z) Low)|exact Root]]).
    all: split; [intro Bad; discriminate (Unique d Double (or_intror (or_introl eq_refl)) Bad)|].
    all: unfold describes,incoming_float; rewrite E; exact (f_equal (@Some Z) Lane).
Qed.

Lemma shim_setup rt md g u addr target ys m :
  let entry := push_address u addr in let inner := mkFunctionCall target g ys m (push_address (preload md g u) addr) in
  let v := set_reg S64 RSI (read_at S64 (bytes entry) (stack entry+8)) entry in
  let t := if 1 <? stack_words g then set_reg S64 RAX (read_at S64 (bytes entry) (stack entry+16)) v else v in
  8 <= stack u -> 0 < stack_words g -> direct_mode md g = true -> before_setup rt inner Original t.
Proof.
  intros entry inner v t Low Positive Mode.
  assert (Read : forall d, 0 <= d -> read_at S64 (bytes entry) (stack entry+8+d) = read_at S64 (bytes u) (stack u+d)).
  { intros d D. unfold entry. rewrite pushed_stack by assumption. replace (stack u-8+8+d) with (stack u+d) by ring.
    unfold push_address. cbn [bytes set_reg set_bytes]. rewrite wrap_small by (pose proof (get_reg_range S64 RSP u); fold (stack u) in *; lia).
    rewrite read_write_at_apart; [reflexivity|cbn; lia]. }
  pose proof (Read 0 ltac:(lia)) as First. rewrite !Z.add_0_r in First.
  pose proof (Read 8 ltac:(lia)) as Second. rewrite <- Z.add_assoc in Second. change (8+8) with 16 in Second.
  unfold t,v,inner,preload. rewrite First,Second,Mode,(proj2 (Z.ltb_lt _ _) Positive).
  destruct (1 <? stack_words g); split; [repeat split; reflexivity|split; [reflexivity|intros [] _; reflexivity]|repeat split; reflexivity|split; [reflexivity|intros [] _; reflexivity]].
Qed.

(** The collector reads only memory and the low 64 bits of each
    register. Either state therefore supplies the same incoming roots. *)
Lemma setup_roots rt inner t w md K m ro fr : before_setup rt inner Original t ->
  (SelectRetained.incoming_roots w md K m ro t fr <->
   SelectRetained.incoming_roots w md K m ro (call_machine inner) fr).
Proof.
  intros [(B & M & SP & BP & DI) [_ Reg]].
  assert (G : forall r, get_reg S64 r t = get_reg S64 r (call_machine inner)).
  { intros []; try assumption; apply Reg; reflexivity. }
  assert (Read : forall loc, incoming (World t m ro (fun _ => CNone)) loc =
    incoming (World (call_machine inner) m ro (fun _ => CNone)) loc).
  { intros [r|r|i]; unfold incoming,root_word,sp; cbn [initial].
    - destruct (Amd64Asm.sized_register _ _); [cbn [option_map]; now rewrite G|reflexivity].
    - reflexivity.
    - now rewrite B,SP. }
  split; intros Roots n P; destruct (Roots n P) as (addr & low & p & lw & Source & Temp & Word & Home);
    exists addr,low,p,lw.
  all: split; [exact Source|]; split; [exact Temp|]; split.
  all: try now rewrite <- Read.
  all: try now rewrite Read.
  all: eapply SelectRetained.home_change; [exact Home|reflexivity|auto|auto|intros x _; now rewrite B,M].
Qed.
