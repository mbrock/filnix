(** The adapter must leave the caller's stack intact. We show that
    both return addresses and the saved value of RBX fit below the
    lowest slot the caller uses. *)

From Stdlib Require Import String List ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64ProcedureLoop Amd64AllocatedHome Amd64File Gimso SelectRep SelectStack
  SelectPacket SelectStubFrame SelectGenericSetup SelectGenericEntry SelectCall SelectOutgoing
  SelectWire SelectInstall SelectHomes SelectEntry SelectGenericRead Amd64AuditWorld.
From Backend Require SelectRetained SelectGenericWords SelectMixedWire SelectMixedCaller SelectMixed.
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

Lemma before_body md g c s u v b args addr need h t :
  let adapter := push_address v addr in let a := ready_bank c adapter need h in
  let pop := stack_bytes (stack_words g) in let out := preload md g t in
  prepared s u v b args -> tls s = tls (call_machine c) -> 24 <= stack u -> SelectGenericRead.installed a t pop ->
  mapped out = mapped u /\ stack out + pop = stack u - 16 /\ tls out = tls s /\
  (forall x, (x < stack out \/ stack u <= x) -> ~ cc s x -> bytes out x = bytes u x) /\
  get_reg S64 RBP out = get_reg S64 RBP u /\ get_reg S64 RBX out = tls s /\
  read_at S64 (bytes out) (stack out+pop) = get_reg S64 RBX u /\
  read_at S64 (bytes out) (stack out+pop+8) = wrap S64 addr /\
  (forall r, In r callee_saved_hregs -> r <> HRbx -> get_reg S64 (home_register r) out = get_reg S64 (home_register r) u).
Proof.
  intros adapter a pop out Prep TLS Low (Room & _ & Pos & Map & Keep & Same).
  destruct (before_loads c s u v b args addr need h Prep TLS Low) as (M & SP & Thread & B & BP & BX & Saved & Addr & Reg).
  fold adapter a in M,SP,Thread,B,BP,BX,Saved,Addr,Reg.
  destruct (preload_fields md g t) as (Bytes & Pages & Other). fold out in Bytes,Pages,Other.
  assert (Stack : stack out = stack t) by (unfold stack; rewrite Other by (cbn; intuition discriminate); reflexivity).
  assert (Above : forall d, stack a <= d -> read_at S64 (bytes out) d = read_at S64 (bytes a) d).
  { intros d D. rewrite Bytes. apply read_at_agree. intros; apply Same; lia. }
  split; [congruence|]. split; [lia|]. split.
  - unfold tls at 1. rewrite Other,Keep by (cbn; intuition discriminate). exact Thread.
  - split; [intros x X C; rewrite Bytes,Same by lia; apply B; auto; lia|].
    split; [rewrite Other,Keep by (cbn; intuition discriminate); exact BP|].
    split; [rewrite Other,Keep by (cbn; intuition discriminate); exact BX|].
    replace (stack out+pop) with (stack a) by lia. rewrite !Above by lia.
    split; [exact Saved|]. split; [exact Addr|]. intros r R Ne.
    rewrite Other,Keep by (destruct r; cbn in R |- *; intuition discriminate). now apply Reg.
Qed.

(** A private entry reads each public word from the same slot or
    from the register that the shim loaded from that slot. *)
Lemma preload_inputs md g t addr w :
  let entry := push_address (preload md g t) addr in
  let pub := World (push_address t addr) (objects w) (read_only w) (authority w) in
  8 <= stack t -> initial w = entry -> forall loc, In loc (inputs g) ->
    incoming w (direct_location (direct_mode md g) loc) = incoming pub loc.
Proof.
  intros entry pub Low Init.
  assert (Transfer : forall loc, In loc (inputs g) ->
    incoming w (direct_location (direct_mode md g) loc) = incoming pub loc).
  { pose proof (SelectMixedWire.distinct_lanes (map word_class (Abi.fast_params (fn_params g))) bank 0 0
      (incl_refl _) ltac:(repeat constructor; cbn; intuition discriminate) ltac:(lia)) as L.
    change (map fst bank) with (form_short_regs Plan.Registers) in L.
    assert (Range : forall loc, In loc (inputs g) -> match loc with
      | LocReg r => In r (map fst bank) | LocXmm _ => True | LocStack i => 0 <= i < stack_words g end).
    { unfold inputs,stack_words,typed_locations. destruct (bank_locations _ _ _ _) as [[ls top] nx].
      intros loc Hit. pose proof (proj2 (proj2 (proj2 L)) loc Hit) as H. destruct loc; auto. }
    intros loc Hit. specialize (Range loc Hit). destruct (preload_fields md g t) as (Bytes & _ & Reg).
    assert (SP : stack (preload md g t) = stack t) by (apply Reg; discriminate).
    destruct loc as [r|r|i].
    - destruct Range as [<-|[<-|[<-|[<-|[]]]]]; unfold incoming,root_word; rewrite Init;
        unfold entry,preload; destruct (_ && _)%bool; try destruct (1 <? stack_words g); destruct (direct_mode md g); reflexivity.
    - now destruct (direct_mode md g).
    - assert (Copy : incoming w (LocStack i) = incoming pub (LocStack i)).
      { unfold incoming,Amd64AuditWorld.sp,pub. cbn [initial]. rewrite Init. fold (stack entry) (stack (push_address t addr)).
        unfold entry. rewrite !pushed_stack by lia. unfold push_address. cbn [bytes set_reg set_bytes].
        now rewrite Bytes,SP. }
      rewrite <- Copy. destruct (direct_mode md g) eqn:Mode; [|reflexivity].
      assert (Value : incoming w (LocStack i) = Some (read_at S64 (bytes t) (stack t + 8*i))).
      { rewrite Copy. change (Some (read_at S64 (bytes (push_address t addr)) (stack (push_address t addr)+8+8*i)) =
          Some (read_at S64 (bytes t) (stack t + 8*i))).
        rewrite pushed_stack by assumption. replace (stack t-8+8) with (stack t) by lia.
        unfold push_address. cbn [bytes set_reg set_bytes]. rewrite wrap_small by (pose proof (get_reg_range S64 RSP t); unfold stack in *; lia).
        rewrite read_write_at_apart; [reflexivity|change (Z.of_nat (size_bytes S64)) with 8; lia]. }
      cbn [direct_location]. destruct (i =? 0) eqn:Zero; [apply Z.eqb_eq in Zero; subst i|destruct (i =? 1) eqn:One; [apply Z.eqb_eq in One; subst i|reflexivity]].
      all: rewrite Value; unfold incoming,root_word; rewrite Init; unfold entry,preload; rewrite Mode,(proj2 (Z.ltb_lt 0 (stack_words g)) ltac:(lia)).
      + change (8*0) with 0. rewrite Z.add_0_r. destruct (1 <? stack_words g);
          change (Some (wrap S64 (wrap S64 (read_at S64 (bytes t) (stack t)))) = Some (read_at S64 (bytes t) (stack t)));
          now rewrite wrap_wrap,wrap_small by apply read_at_range.
      + rewrite (proj2 (Z.ltb_lt 1 (stack_words g)) ltac:(lia)).
        change (Some (wrap S64 (wrap S64 (read_at S64 (bytes t) (stack t+8)))) = Some (read_at S64 (bytes t) (stack t+8))).
        now rewrite wrap_wrap,wrap_small by apply read_at_range. }
  exact Transfer.
Qed.

Lemma bind_packet w R all ps ys zs mode : adapted R ps ys zs ->
  incl ps all -> (forall n k, In (k,n) all -> In (P,n) all -> k = P) ->
  forall i ls src env,
  Forall2 (fun wl z => SelectMixed.arrived w (word_class (fst wl)) (direct_location mode (snd wl)) z)
    (combine (SelectGenericWords.params i ps) ls) zs -> paired_at w R all ps src env ->
  paired_at w R all [] (sources ps (map (direct_location mode) ls) src)
    (fold_left (fun e px => Term.put (snd (fst px)) (snd px) e) (combine ps ys) env).
Proof.
  intro Given. induction Given; intros Sub Unique i ls src env Lines Old; [exact Old|..].
  - destruct H as [<-|[<-|[<-|[]]]]; destruct ls as [|loc ls]; inversion Lines as [|? ? ? ? Word Rest]; subst.
    all: cbn [sources map combine fold_left fst snd]; eapply IHGiven with (i:=i+1);
      [intros p M; apply Sub; now right|exact Unique|exact Rest|eapply paired_next; [exact Old|]];
      split; [intro Bad; discriminate (Unique _ _ (Sub _ (or_introl eq_refl)) Bad)|].
    + cbn [SelectRep.describes]. cbn [SelectMixed.arrived fst snd word_class] in Word. now rewrite Word.
    + exact Word.
    + exact Word.
  - destruct ls as [|loc [|low ls]]; inversion Lines as [|? ? ? ? Word Rest]; subst;
      inversion Rest as [|? ? ? ? Lower End]; subst.
    cbn [sources map combine fold_left fst snd]. eapply IHGiven with (i:=i+1);
      [intros p M; apply Sub; now right|exact Unique|exact End|].
    eapply paired_next; [exact Old|]. split; [apply Sub; now left|]. split; [exact Word|now exists lw].
Qed.

Lemma paired_packet md g R ys zs u addr :
  let t := preload md g u in let entry := push_address t addr in
  receipt R (fn_params g) ys zs u -> 8 <= stack t ->
  (forall n k, In (k,n) (fn_params g) -> In (P,n) (fn_params g) -> k = P) ->
  forall w, initial w = entry -> paired_at w R (fn_params g) [] (direct_args md g) (bindings g ys).
Proof.
  intros t entry (Given & Fits & Packet) Bound Unique w Init.
  assert (Low : 8 <= stack u).
  { unfold stack,t in Bound. now rewrite (proj2 (proj2 (preload_fields md g u))) in Bound by discriminate. }
  set (pub := World (push_address u addr) (objects w) (read_only w) (authority w)).
  set (ws := SelectGenericWords.params 0 (fn_params g)) in *.
  assert (Sent : SelectMixedWire.packet ws zs (initial pub) (sp pub+8)).
  { change (sp pub) with (stack (push_address u addr)). rewrite pushed_stack by assumption.
    replace (stack u-8+8) with (stack u) by ring. eapply SelectMixedWire.packet_change; [exact Packet| |reflexivity|].
    - intros r Hit. unfold pub,push_address. cbn [initial]. rewrite get_set_reg_other;
        [reflexivity|destruct Hit as [<-|[<-|[<-|[<-|[]]]]]; discriminate].
    - intros q Q _. unfold pub,push_address. cbn [initial bytes set_reg set_bytes].
      rewrite wrap_small by (pose proof (get_reg_range S64 RSP u); unfold stack in *; lia).
      apply write_bytes_outside. right. change (stack u - 8 + 8 <= q). lia. }
  pose proof (SelectMixedCaller.received pub ws zs Fits _ (proj1 (proj2 (SelectMixedWire.wire_layout ws))) Sent) as Read.
  assert (Layout : inputs g = SelectMixedWire.locations ws).
  { unfold inputs,SelectMixedWire.locations,typed_locations. now rewrite (SelectGenericWords.classes _ 0). }
  rewrite <- Layout in Read. pose proof (preload_inputs md g u addr w Low Init) as Transfer.
  assert (X : xmm_bits (initial w) = xmm_bits (initial pub)).
  { rewrite Init. unfold entry,t,preload. destruct (_ && _)%bool; try destruct (1 <? stack_words g); reflexivity. }
  unfold direct_args,bindings. eapply bind_packet with (i:=0); [exact Given|apply incl_refl|exact Unique| |now intros n].
  fold ws. clear -Read Transfer X. fold pub in Transfer. clearbody ws. revert Transfer zs Read. generalize (inputs g).
  induction ws as [|op ws IH]; intros [|loc ls] Transfer zs Read;
    inversion Read as [|? ? ? ? Word Rest]; subst; constructor.
  - specialize (Transfer loc (or_introl eq_refl)). cbn [fst snd] in Word |- *.
    unfold SelectMixed.arrived,incoming_float in Word |- *. destruct loc; destruct (direct_mode md g);
      cbn [direct_location] in Transfer |- *;
      repeat match goal with | |- context [if ?b then _ else _] => destruct b end;
      now rewrite ?Transfer,?X.
  - apply IH; [intros l Hit; apply Transfer; now right|exact Rest].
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
  all: eapply SelectRetained.home_change; [exact Home|reflexivity|auto|auto|auto|intros x _; now rewrite B,M].
Qed.
