(** A private call can use RSI and RAX for the first two words that
    overflow either register bank. The caller loads them last because
    it uses RAX to fill the XMM registers. We follow both words across
    the call along with the rest of the packet. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64File Amd64AuditWorld Amd64AuditTransfer
  Amd64Xmm Amd64AllocatedHome Amd64StaticUsesLines Located Gimso SelectRep SelectFile SelectFragment
  SelectMoves SelectPacket SelectStack SelectSpill SelectReservation SelectCall SelectWire SelectMixed
  SelectStubReload SelectMixedWire SelectMixedLoad SelectMixedSend SelectMixedCaller.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition last_load from j w loc := match private_reg w loc with
  | Some r => load from j w r | None => [] end.

Definition setup rc ws := let ls := locations ws in
  reserve (reservation ws) ++ (emit_args (spill_lines true) (Caller rc) 0 ws ls ++
  emit_args register_lines (Caller rc) 0 ws ls) ++ emit_args last_load (Caller rc) 0 ws ls.

(** The private path drops some stack stores and adds only loads.
    The resume and inventory checks can therefore reuse their public proofs. *)
Lemma setup_forall (P : line -> Prop) rc ws : Forall P (SelectMixedCaller.setup rc ws) ->
  (forall src r, Forall P (rword_reg_load rc src r)) -> Forall P (setup rc ws).
Proof.
  unfold SelectMixedCaller.setup,setup. rewrite !Forall_app. intros [Space [Stack Reg]] Load.
  split; [exact Space|]. enough (Forall P (emit_args (spill_lines true) (Caller rc) 0 ws (locations ws)) /\
    Forall P (emit_args last_load (Caller rc) 0 ws (locations ws))) by tauto.
  clear Space Reg. revert Stack. generalize (locations ws),0.
  induction ws as [|[k src] ws IH]; intros [|loc ls] j Stack; try (split; constructor).
  cbn [emit_args] in Stack |- *. rewrite !Forall_app in Stack |- *. destruct Stack as [Head Tail].
  destruct (IH ls (j+1) Tail) as [Early Last]. unfold spill_lines,deferred,last_load.
  destruct (private_reg _ _) as [r|]; rewrite ?Forall_app; repeat apply conj;
    first [apply Forall_nil | exact Early | exact Last | exact Head | exact (Load src r)].
Qed.

Lemma private_moves rc ws : forall ls j acc,
  rprivate_stack_args_acc rc ws ls acc = rev acc ++ emit_args (spill_lines true) (Caller rc) j ws ls /\
  rprivate_reg_args_acc rc ws ls acc = rev acc ++ emit_args last_load (Caller rc) j ws ls.
Proof.
  induction ws as [|[k src] ws IH]; intros [|loc ls] j acc; cbn [rprivate_stack_args_acc rprivate_reg_args_acc emit_args];
    try (unfold rev'; rewrite <- rev_alt,app_nil_r; now split).
  rewrite (proj1 (IH ls (j+1) _)),(proj2 (IH ls (j+1) _)),!rev_append_rev,!rev_app_distr,!rev_involutive,<- !app_assoc.
  unfold last_load,spill_lines,deferred. destruct loc; destruct (private_reg _ _); now split.
Qed.

Lemma private_lines rc ws target :
  direct_lines rc true ws target = (setup rc ws ++ direct_lines rc true [] target) ++ release (reservation ws).
Proof.
  destruct (private_moves rc ws (locations ws) 0 []) as [Stack Reg].
  pose proof (proj2 (caller_lines rc ws (locations ws) 0 [])) as Bank.
  unfold setup,direct_lines,rprivate_call,reservation. unfold locations in *.
  destruct (typed_locations ws Plan.Registers) as [[ls ns] nx]. cbn [fst snd rev app] in *.
  rewrite Stack,Reg,Bank. unfold reserve,release. cbn [typed_locations bank_locations map]. now rewrite <- !app_assoc.
Qed.

(** A later load leaves an earlier word alone because the two stack
    positions are distinct. Neither load writes a normal argument. *)
Definition late v loc z := match loc with
  | LocStack i => if i =? 0 then get_reg S64 RSI v = z else if i =? 1 then get_reg S64 RAX v = z else True
  | _ => True end.

Definition unchanged v t ls := bytes t = bytes v /\ mapped t = mapped v /\ xmm_bits t = xmm_bits v /\
  kept_regs v t [RSI;RAX] /\ (~ In (LocStack 0) ls -> get_reg S64 RSI t = get_reg S64 RSI v) /\
  (~ In (LocStack 1) ls -> get_reg S64 RAX t = get_reg S64 RAX v).

Section Last.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (rc : rctx) (u : machine).
Let s := call_machine c.

Lemma last_one w z loc v j : readable a c lo l rc u w z -> fits_word w z -> sources_intact rc s u v ->
  trace a c lo l (last_load (Caller rc) j w loc) v (fun t => unchanged v t [loc] /\ late t loc z).
Proof.
  destruct w as [k src]. intros Read Fit Same. pose proof (fits_full _ _ Fit) as Full.
  destruct Fit as (h & K & _). unfold last_load,private_reg. rewrite K.
  destruct loc as [r|x|i]; try (repeat split; intros; reflexivity).
  unfold late. destruct (i =? 0) eqn:E.
  - apply Z.eqb_eq in E. subst i. eapply trace_move; [exact (Read v ("si",RSI) (or_introl eq_refl) Same)|].
    split; [|rewrite get_set_reg_same by reflexivity; exact Full].
    repeat split.
    + intros q Away. apply get_set_reg_other. intro Eq. apply Away. now left.
    + intro Away. exfalso. apply Away. now left.
  - destruct (i =? 1) eqn:F; [|repeat split; intros; reflexivity].
    apply Z.eqb_eq in F. subst i. eapply trace_move; [exact (Read v ("a",RAX) (or_intror (or_introl eq_refl)) Same)|].
    split; [|rewrite get_set_reg_same by reflexivity; exact Full].
    repeat split.
    + intros q Away. apply get_set_reg_other. intro Eq. apply Away. right. now left.
    + intro Away. exfalso. apply Away. now left.
Qed.

Lemma last_pass ws zs : Forall2 (readable a c lo l rc u) ws zs -> Forall2 fits_word ws zs ->
  forall ls j v, NoDup ls -> Forall2 permitted_lane (map word_class ws) ls -> sources_intact rc s u v ->
  trace a c lo l (emit_args last_load (Caller rc) j ws ls) v
    (fun t => unchanged v t ls /\ Forall2 (fun wl z => late t (snd wl) z) (combine ws ls) zs).
Proof.
  intros Loads Fits. induction Fits as [|w z ws zs Fit Fits IH]; intros ls j v ND Shape Same;
    inversion Shape as [|? loc ? rest Lane Tail]; subst.
  - split; [repeat split; intros; reflexivity|constructor].
  - inversion ND as [|? ? Fresh More]; subst. inversion Loads as [|? ? ? ? Read Reads]; subst.
    cbn [emit_args]. eapply trace_app; [exact (last_one w z loc v j Read Fit Same)|].
    intros t [(B & M & X & G & Si & Ax) First].
    assert (Next : sources_intact rc s u t).
    { destruct Same as (Slots & Map & BP & Reg). split; [unfold contents in *; now rewrite B|].
      split; [congruence|]. split; [rewrite G by (cbn; intuition discriminate); exact BP|].
      intro g. rewrite G by (destruct g; cbn; intuition discriminate). apply Reg. }
    rewrite <- (app_nil_r (emit_args _ _ _ _ _)). eapply trace_app; [exact (IH Reads _ _ t More Tail Next)|].
    intros out [(B' & M' & X' & G' & Si' & Ax') Packet]. split.
    + split; [congruence|]. split; [congruence|]. split; [congruence|].
      split; [intros r Away; now rewrite G',G by assumption|]. split; intro Away;
        [rewrite Si',Si|rewrite Ax',Ax]; cbn [In] in *; tauto.
    + constructor; [|exact Packet]. destruct loc as [r|x|i]; try exact I. cbn [late snd] in First |- *.
      destruct (i =? 0) eqn:E; [apply Z.eqb_eq in E; subst; now rewrite Si'|].
      destruct (i =? 1) eqn:F; [apply Z.eqb_eq in F; subst; now rewrite Ax'|exact I].
Qed.
End Last.

(** The return address goes below the packet. The call also writes
    RDI, which belongs to neither argument bank. *)
Lemma received w v t ws zs ls : Forall2 fits_word ws zs ->
  Forall2 permitted_lane (map word_class ws) ls ->
  (forall i, In (LocStack i) ls -> 0 <= i) ->
  (forall r, In r bank -> get_reg S64 (snd r) (initial w) = get_reg S64 (snd r) v) ->
  xmm_bits (initial w) = xmm_bits v ->
  (forall p, sp w + 8 <= p -> bytes (initial w) p = bytes v p) ->
  get_reg S64 RSI (initial w) = get_reg S64 RSI t -> get_reg S64 RAX (initial w) = get_reg S64 RAX t ->
  Forall2 (ready true (carried v (sp w + 8))) (combine ws ls) zs ->
  Forall2 (fun wl z => late t (snd wl) z) (combine ws ls) zs ->
  Forall2 (fun wl z => arrived w (word_class (fst wl)) (snd wl) z) (combine ws (map (direct_location true) ls)) zs.
Proof.
  intro Fits. revert ls. induction Fits as [|[k src] z ws zs (h & K & Fit) Fits IH];
    intros ls Shape Range Bank X B Si Ax Early Last; inversion Shape as [|? loc ? rest Lane Tail]; subst; [constructor|].
  inversion Early as [|? ? ? ? First More]; subst. inversion Last as [|? ? ? ? Now Later]; subst.
  constructor; [|apply IH; try assumption; intros; apply Range; now right].
  unfold ready,deferred,private_reg in First. cbn [fst snd] in First. rewrite K in First.
  cbn [fst snd word_class] in *. destruct loc as [name|x|i]; cbn [carried fst snd] in First.
  - destruct Lane as [Int _]. destruct First as (q & R & E).
    specialize (Bank (name,q) R). cbn [snd] in Bank. rewrite <- Bank in E.
    destruct k; try discriminate; destruct R as [D|[D|[D|[D|[]]]]]; inversion D; subst; reflexivity.
  - destruct Lane as [Float _]. destruct First as (q & R & E).
    destruct k; try discriminate; unfold arrived,incoming_float; cbn [direct_location]; rewrite R,X; now rewrite <- E.
  - unfold direct_location. cbn [late snd] in Now. specialize (Range i (or_introl eq_refl)).
    assert (At : incoming w (if i =? 0 then LocReg "si" else if i =? 1 then LocReg "a" else LocStack i) = Some z).
    { destruct (i =? 0); [change (Some (get_reg S64 RSI (initial w)) = Some z); now rewrite Si,Now|].
      destruct (i =? 1); [change (Some (get_reg S64 RAX (initial w)) = Some z); now rewrite Ax,Now|].
      unfold incoming. f_equal. rewrite <- First. apply read_at_agree. intros n N. apply B. lia. }
    destruct (i =? 0), (i =? 1); destruct k; try exact At;
      unfold arrived,incoming_float; rewrite At; cbn [option_map]; now rewrite <- Fit,wrap_wrap.
Qed.

Theorem build_packet {rt code} (a : addresses rt code) c lo l rc u ws zs :
  let s := call_machine c in let pop := reservation ws in
  Forall2 (readable a c lo l rc u) ws zs -> Forall2 fits_word ws zs ->
  0 <= pop <= stack_slack -> 8 <= stack u - pop -> limit s <= stack u -> stack u <= stack s ->
  stack u <= at_slot s (depth rc) ->
  (forall p, stack u - pop <= p -> p+8 <= stack u -> accessible S64 p u = true) ->
  trace a c lo l (setup rc ws) u (fun out => sources_intact rc s u out /\ stack out = stack u - pop /\
    (forall p, p < stack out \/ stack u <= p -> bytes out p = bytes u p) /\
    forall h addr w, initial w = push_address (prepare true h (tls s) out) addr ->
    Forall2 (fun wl z => arrived w (word_class (fst wl)) (snd wl) z)
      (combine ws (map (direct_location true) (locations ws))) zs).
Proof.
  intros s pop Loads Fits Room Enough Floor High Low Map. unfold setup. fold pop.
  eapply trace_app; [exact (reserve_packet a c lo l u pop Room ltac:(lia))|]. intros t (SP & B & M & _ & G).
  eapply trace_app.
  { apply (transmit_with a c lo l true t (stack u) (Caller rc) ws zs); fold s pop; try lia; try exact Fits.
    - unfold accessible. rewrite M,SP. exact Map.
    - exact (home_supply a c lo l rc u t ws zs Low B M G Loads Fits 0). }
  intros v (Map' & Reg & Same & Packet). rewrite B in Same.
  assert (Keep : sources_intact rc s u v).
  { apply (intact_homes c rc u v); [exact Low|congruence|intros; apply Same; auto|].
    intros r Away. rewrite Reg,G; cbn [In] in *; tauto. }
  destruct (wire_layout ws) as (ND & Shape & _ & _ & Range).
  rewrite <- (app_nil_r (emit_args _ _ _ _ _)). eapply trace_app;
    [exact (last_pass a c lo l rc u ws zs Loads Fits _ 0 v ND Shape Keep)|].
  intros out [(Bytes & Mapping & X & Reg' & _) Late].
  assert (Ptr : stack out = stack t) by (unfold stack; now rewrite Reg',Reg by (cbn; intuition discriminate)).
  split.
  - destruct Keep as (Slots & Maps & BP & Homes). split; [unfold contents in *; now rewrite Bytes|].
    split; [congruence|]. split; [rewrite Reg' by (cbn; intuition discriminate); exact BP|].
    intro g. rewrite Reg' by (destruct g; cbn; intuition discriminate). apply Homes.
  - rewrite Ptr. split; [exact SP|]. split; [now rewrite Bytes|]. intros h addr w Init.
    assert (Base : sp w + 8 = stack t).
    { unfold sp. rewrite Init,pushed_stack; change (stack (prepare true h (tls s) out)) with (stack out); lia. }
    eapply (received w v out); [exact Fits|exact Shape|intros i H; exact (proj1 (Range i H))| | | | | |now rewrite Base|exact Late].
    + intros r R. rewrite Init,<- Reg' by (destruct R as [<-|[<-|[<-|[<-|[]]]]]; cbn; intuition discriminate).
      destruct R as [<-|[<-|[<-|[<-|[]]]]]; reflexivity.
    + now rewrite Init,<- X.
    + intros p P. rewrite Init,<- Bytes. unfold push_address. cbn [bytes set_reg set_bytes]. unfold write_at.
      rewrite write_bytes_outside; [reflexivity|]. change (Z.of_nat (size_bytes S64)) with 8.
      change (stack (prepare true h (tls s) out)) with (stack out). rewrite wrap_small; [lia|].
      pose proof (get_reg_range S64 RSP out). fold (stack out) in H. lia.
    + now rewrite Init.
    + now rewrite Init.
Qed.
