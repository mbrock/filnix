(** The caller loads words from their homes, the thunk from its frame
    and the adapter from the thread buffer. All three write the stack
    packet first and fill the two banks of registers last. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Layout Regs EmitObject EmitThunk Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect Amd64Xmm Amd64File
  Amd64AllocatedHome Amd64StaticUsesLines Amd64AuditTransfer Amd64EmitStack Located Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectPacket SelectStack SelectSpill SelectOutgoing SelectStubReload
  SelectMixed SelectMixedWire SelectMixedLoad SelectMixedBank.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive sender := Caller (rc : rctx) | Thunk (g : string) | Adapter.

Definition load from j w name := match from,w with
  | Caller rc,Wf _ src => rword_reg_load rc src name
  | Adapter,Wf _ src => match channel_offset src with
    | Some off => [ins "mov" "q" [mem off "rbx"; reg (reg64 name)]]
    | None => todo "adapter source" end
  | Thunk g,Wf k _ => if String.eqb name "a" then adapter_load k (AoMem (-32-8*j) "rbp") g
    else [fetch j (reg64 name)] end.

Definition register_lines from j w loc := match loc with
  | LocReg r => load from j w r
  | LocXmm x => load from j w "a" ++ to_xmm (word_class w) "a" x
  | LocStack _ => [] end.

Definition stack_lines from j w loc := match loc with
  | LocStack i => load from j w "a" ++ [ins "mov" "q" [reg "rax"; mem (8*i) "rsp"]]
  | _ => [] end.

(** The private caller leaves two holes in the stack packet. It must
    wait until the XMM loads finish before it can reuse RAX. *)
Definition deferred (private : bool) w loc := if private then private_reg w loc else None.
Definition spill_lines private from j w loc := match deferred private w loc with
  | Some _ => [] | None => stack_lines from j w loc end.
Definition ready private (P : Plan.word * location -> Z -> Prop) wl z :=
  match deferred private (fst wl) (snd wl) with Some _ => True | None => P wl z end.

Fixpoint emit_args (part : sender -> Z -> Plan.word -> location -> list line) from j ws ls :=
  match ws,ls with
  | w::ws',loc::ls' => part from j w loc ++ emit_args part from (j+1) ws' ls'
  | _,_ => [] end.

Lemma caller_lines rc ws : forall ls j acc,
  rtyped_stack_args_acc rc ws ls acc = rev acc ++ emit_args stack_lines (Caller rc) j ws ls /\
  rtyped_register_args_acc rc ws ls acc = rev acc ++ emit_args register_lines (Caller rc) j ws ls.
Proof.
  induction ws as [|[k src] ws IH]; intros [|loc ls] j acc; cbn [rtyped_stack_args_acc rtyped_register_args_acc emit_args];
    try (unfold rev'; rewrite <- rev_alt,app_nil_r; now split).
  rewrite (proj1 (IH ls (j+1) _)),(proj2 (IH ls (j+1) _)),!rev_append_rev,!rev_app_distr,!rev_involutive,<- !app_assoc.
  destruct loc; now split.
Qed.

Lemma thunk_lines g ws : forall ls j, Forall2 permitted_lane (map word_class ws) ls ->
  adapter_stack (saved_words ws j) ls g = emit_args stack_lines (Thunk g) j ws ls /\
  adapter_registers (saved_words ws j) ls g = emit_args register_lines (Thunk g) j ws ls.
Proof.
  induction ws as [|[k src] ws IH]; intros ls j L; inversion L as [|? loc ? rest First Tail]; subst; [now split|].
  cbn [adapter_stack adapter_registers saved_words emit_args]. destruct (IH _ (j+1) Tail) as [-> ->].
  destruct loc; try now split. destruct First as [K [q Lane]].
  assert (Full : is_single k = false) by (destruct k; try discriminate; reflexivity).
  rewrite Full. destruct Lane as [E|[E|[E|[E|[]]]]]; inversion E; now split.
Qed.

Section Send.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).

Definition scratch v t z := bytes t = bytes v /\ mapped t = mapped v /\ kept_regs v t [RAX] /\
  xmm_bits t = xmm_bits v /\ get_reg S64 RAX t = z.

Definition available from j w z v :=
  trace a c lo l (load from j w "a") v (fun t => scratch v t z) /\
  forall name r, In (name,r) bank -> moves a c lo l v (load from j w name) (set_reg S64 r z v).

Lemma fits_full w z : fits_word w z -> wrap S64 z = z.
Proof.
  intros (h & K & E). rewrite <- E. apply wrap_wider. destruct (word_class w); cbn; lia.
Qed.

Lemma from_home rc j u w z v : readable a c lo l rc u w z -> fits_word w z ->
  sources_intact rc (call_machine c) u v -> available (Caller rc) j w z v.
Proof.
  destruct w as [k src]. intros Read Fits Same. split.
  - eapply trace_move; [exact (Read v ("a",RAX) (or_intror (or_introl eq_refl)) Same)|].
    split; [reflexivity|]. split; [reflexivity|]. split.
    + intros q Ne. apply get_set_reg_other. intro E. apply Ne. now left.
    + split; [reflexivity|]. rewrite get_set_reg_same by reflexivity. now apply (fits_full (Wf k src)).
  - intros name r Lane. exact (Read v (name,r) (or_intror (or_intror Lane)) Same).
Qed.

Lemma from_cell g j w z v top : cell c v top j z -> fits_word w z -> available (Thunk g) j w z v.
Proof.
  destruct w as [k src]. intros Cell Fits. split.
  - rewrite <- (app_nil_r (load _ _ _ _)). eapply trace_app; [exact (reload_value a c lo l v top j k z g Cell)|].
    intros t ->. split; [unfold loaded; destruct (is_single k); reflexivity|].
    split; [unfold loaded; destruct (is_single k); reflexivity|]. split.
    + intros q Ne. assert (q <> RAX) by (intro E; apply Ne; now left). unfold loaded.
      destruct (is_single k); now rewrite !get_set_reg_other by assumption.
    + split; [unfold loaded; destruct (is_single k); reflexivity|exact (loaded_word k src z v Fits)].
  - intros name r Lane. assert (E : String.eqb name "a" = false /\ spells (reg64 name) r).
    { destruct Lane as [E|[E|[E|[E|[]]]]]; inversion E; now split. }
    cbn [load]. rewrite (proj1 E). exact (fetch_word a c lo l v top j z _ _ Cell (proj2 E)).
Qed.

Definition stacked v base (wl : Plan.word * location) z := match snd wl with
  | LocStack i => read_at S64 (bytes v) (base+8*i) = z | _ => True end.

Lemma register_one from j w loc z v base : permitted_lane (word_class w) loc -> fits_word w z ->
  available from j w z v -> stacked v base (w,loc) z ->
  trace a c lo l (register_lines from j w loc) v (fun t => stores v t [loc] /\ carried t base (w,loc) z).
Proof.
  intros Lane Fits [Read Reg] Stack. destruct loc as [name|x|i].
  - destruct Lane as [_ [r R]]. eapply trace_move; [exact (Reg name r R)|].
    split; [now apply stores_reg|]. exists r. split; [exact R|]. rewrite get_set_reg_same by reflexivity. now apply (fits_full w).
  - destruct Lane as [Float (i & I & ->)]. destruct (xmm_name i I) as (r & Name & _).
    destruct Fits as (h & K & Fit). unfold register_lines. eapply trace_app; [exact Read|].
    intros t (B & M & G & X & Value). eapply trace_move; [exact (to_lane a c lo l t _ i r z Float I Name Fit Value)|].
    split; [eapply stores_rax; eassumption|]. exists r. split; [exact Name|].
    unfold set_xmm. cbn [xmm_bits fst]. destruct (xmm_eq r r); [|contradiction].
    rewrite wrap_narrower by (destruct (word_class w); cbn; lia). exact Fit.
  - split; [repeat split; intros; reflexivity|exact Stack].
Qed.

Definition preserves start top v := mapped v = mapped start /\
  (forall p, p < stack start \/ top <= p -> bytes v p = bytes start p) /\ kept_regs start v (RAX::map snd bank).

Fixpoint supply start top from j ws zs := match ws,zs with
  | [],[] => True
  | w::ws',z::zs' => (forall v, preserves start top v -> available from j w z v) /\ supply start top from (j+1) ws' zs'
  | _,_ => False end.

Lemma registers_with private start top from base ws zs : Forall2 fits_word ws zs -> forall j ls v,
  NoDup ls -> Forall2 permitted_lane (map word_class ws) ls -> supply start top from j ws zs ->
  preserves start top v -> Forall2 (ready private (stacked v base)) (combine ws ls) zs ->
  trace a c lo l (emit_args register_lines from j ws ls) v
    (fun t => stores v t ls /\ Forall2 (ready private (carried t base)) (combine ws ls) zs).
Proof.
  intro Fits. induction Fits as [|w z ws zs Fit Fits IH]; intros j ls v ND Shape All Same Stack;
    inversion Shape as [|? loc ? rest Lane Tail]; subst.
  - split; [repeat split; intros; reflexivity|constructor].
  - inversion ND as [|? ? Fresh More]; subst. inversion Stack as [|? ? ? ? First Later]; subst.
    destruct All as [Read All]. cbn [emit_args].
    assert (One : trace a c lo l (register_lines from j w loc) v
      (fun t => stores v t [loc] /\ ready private (carried t base) (w,loc) z)).
    { unfold ready in First |- *. cbn [fst snd] in First |- *. destruct (deferred private w loc) eqn:D.
      - destruct private,loc; try discriminate. split; [repeat split; intros; reflexivity|exact I].
      - exact (register_one from j w loc z v base Lane Fit (Read v Same) First). }
    eapply trace_app; [exact One|].
    intros u [Keep Value]. pose proof Keep as (B & M & G & _).
    assert (Good : preserves start top u).
    { destruct Same as (Map & Bytes & Reg). split; [congruence|]. split; [now rewrite B|].
      intros r Away. now rewrite G,Reg by assumption. }
    assert (Stack' : Forall2 (ready private (stacked u base)) (combine ws rest) zs) by (unfold stacked in *; now rewrite B).
    rewrite <- (app_nil_r (emit_args _ _ _ _ _)). eapply trace_app; [exact (IH _ _ _ More Tail All Good Stack')|].
    intros out [Remain Packet]. split; [eapply stores_more; eassumption|]. constructor; [|exact Packet].
    unfold ready in Value |- *. destruct (deferred _ _ _); [exact I|eapply carries_more; eassumption].
Qed.

Definition registers := registers_with false.

Definition written v t base ls := mapped t = mapped v /\ kept_regs v t [RAX] /\
  forall p, (forall i, In (LocStack i) ls -> p < base+8*i \/ base+8*i+8 <= p) -> bytes t p = bytes v p.

Lemma stack_one from j w loc z v base top : available from j w z v -> stack v = base ->
  limit (call_machine c) - stack_slack <= base -> top <= stack (call_machine c) ->
  top - base <= stack_slack -> (forall p, base <= p -> p+8 <= top -> accessible S64 p v = true) ->
  (forall i, loc = LocStack i -> 0 <= i /\ base+8*i+8 <= top) ->
  trace a c lo l (stack_lines from j w loc) v (fun t => written v t base [loc] /\ stacked t base (w,loc) z).
Proof.
  intros [Read _] SP Floor High Room Map Bound. destruct loc as [name|x|i];
    try (split; [repeat split; intros; reflexivity|exact I]).
  destruct (Bound i eq_refl) as [Low End]. unfold stack_lines. eapply trace_app; [exact Read|].
  intros t (B & M & G & X & Value). assert (Ptr : stack t = base) by (unfold stack in *; rewrite G by (cbn; intuition discriminate); exact SP).
  pose proof (proj1 (get_reg_range S64 RSP v)) as Pos. fold (stack v) in Pos.
  pose proof (write_argument a c lo l t (8*i) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(unfold accessible; rewrite M; apply Map; lia)) as Store.
  rewrite Ptr,Value in Store. eapply trace_move; [exact Store|]. split.
  - split; [exact M|]. split; [exact G|]. intros p Away. rewrite <- B. apply write_bytes_outside. apply Away. now left.
  - cbn [stacked snd bytes set_bytes]. rewrite read_write_at_same. rewrite <- Value. unfold get_reg. apply wrap_wrap.
Qed.

Lemma stack_with private start top from ws zs : let base := stack start in
  limit (call_machine c) - stack_slack <= base -> top <= stack (call_machine c) ->
  top - base <= stack_slack -> (forall p, base <= p -> p+8 <= top -> accessible S64 p start = true) ->
  Forall2 fits_word ws zs -> forall j ls v, NoDup ls -> Forall2 permitted_lane (map word_class ws) ls ->
  (forall i, In (LocStack i) ls -> 0 <= i /\ base+8*i+8 <= top) -> supply start top from j ws zs ->
  preserves start top v -> trace a c lo l (emit_args (spill_lines private) from j ws ls) v
    (fun t => written v t base ls /\ preserves start top t /\ Forall2 (ready private (stacked t base)) (combine ws ls) zs).
Proof.
  intros base Floor High Room Map Fits. induction Fits as [|w z ws zs Fit Fits IH]; intros j ls v ND Shape Bound All Same;
    inversion Shape as [|? loc ? rest Lane Tail]; subst.
  - split; [repeat split; intros; reflexivity|split; [exact Same|constructor]].
  - inversion ND as [|? ? Fresh More]; subst. destruct All as [Read All].
    pose proof Same as (M & B & G). assert (SP : stack v = base) by (apply G; cbn; intuition discriminate).
    assert (One : trace a c lo l (spill_lines private from j w loc) v
      (fun t => written v t base [loc] /\ ready private (stacked t base) (w,loc) z)).
    { unfold spill_lines,ready. cbn [fst snd]. destruct (deferred private w loc).
      - split; [repeat split; intros; reflexivity|exact I].
      - apply (stack_one from j w loc z v base top (Read v Same) SP Floor High Room);
          [unfold accessible; rewrite M; exact Map|intros i E; apply Bound; now left]. }
    cbn [emit_args]. eapply trace_app; [exact One|].
    intros u [(M' & G' & B') First].
    assert (Good : preserves start top u).
    { split; [congruence|]. split.
      - intros p P. rewrite B'; [now apply B|]. intros i [E|[]]. specialize (Bound i (or_introl E)). lia.
      - intros r Away. rewrite <- G by assumption. apply G'. cbn [In] in *. tauto. }
    rewrite <- (app_nil_r (emit_args _ _ _ _ _)). eapply trace_app;
      [exact (IH _ _ _ More Tail ltac:(intros; apply Bound; now right) All Good)|].
    intros out [(Mm & Gg & Bb) [Stable Packet]]. split.
    + split; [congruence|]. split; [intros r Away; now rewrite Gg,G' by assumption|].
      intros p Away. rewrite Bb; [apply B'; intros i [E|[]]; apply Away; now left|intros; apply Away; now right].
    + split; [exact Stable|]. constructor; [|exact Packet]. unfold ready in First |- *.
      destruct (deferred _ _ _); [exact I|]. destruct loc as [name|x|i]; try exact I.
      cbn [stacked snd] in First |- *. rewrite <- First. apply read_at_agree. intros n N. change (0 <= n < 8) in N.
      apply Bb. intros q InQ. assert (q <> i) by (intros ->; contradiction). lia.
Qed.

Definition stack_all := stack_with false.

Theorem transmit_with private start top from ws zs : let base := stack start in let ls := locations ws in
  limit (call_machine c) - stack_slack <= base -> top <= stack (call_machine c) ->
  top - base <= stack_slack -> top = base + SelectReservation.reservation ws ->
  (forall p, base <= p -> p+8 <= top -> accessible S64 p start = true) ->
  Forall2 fits_word ws zs -> supply start top from 0 ws zs ->
  trace a c lo l (emit_args (spill_lines private) from 0 ws ls ++ emit_args register_lines from 0 ws ls) start
    (fun t => mapped t = mapped start /\ kept_regs start t (RAX::map snd bank) /\
      (forall p, p < base \/ top <= p -> bytes t p = bytes start p) /\
      Forall2 (ready private (carried t base)) (combine ws ls) zs).
Proof.
  intros base ls Floor High Room Size Map Fits All. destruct (wire_layout ws) as (ND & Shape & _ & _ & Range).
  assert (Bound : forall i, In (LocStack i) ls -> 0 <= i /\ base+8*i+8 <= top).
  { intros i InL. specialize (Range i InL). lia. }
  eapply trace_app; [apply (stack_with private start top from _ _ Floor High Room Map Fits 0 ls start ND Shape Bound All);
    repeat split; intros; reflexivity|].
  intros v [(M & G & B) [Same Stack]]. rewrite <- (app_nil_r (emit_args _ _ _ _ _)).
  eapply trace_app; [exact (registers_with private start top from base _ _ Fits 0 ls v ND Shape All Same Stack)|].
  intros t [(B' & M' & G' & _) Packet]. split; [congruence|]. split.
  - intros r Away. rewrite G' by assumption. apply G. cbn [In] in *. tauto.
  - split; [|exact Packet]. intros p P. rewrite B'. apply B. intros i InL. specialize (Bound i InL). lia.
Qed.
Definition transmit := transmit_with false.
End Send.
