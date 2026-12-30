(** The caller builds a packet below its frame. The callee reads
    that packet above the return address. The classes of the words
    determine which registers and stack slots each side uses. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst EmitObject Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64File Amd64AuditWorld Amd64AuditTransfer Amd64Xmm
  Amd64AllocatedHome Amd64StaticUsesLines Located Gimso SelectRep SelectFile SelectFragment
  SelectMoves SelectPacket SelectStack SelectSpill SelectReservation SelectCall SelectStubReload
  SelectMixed SelectMixedWire SelectMixedLoad SelectMixedSend.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma received w ws zs : Forall2 fits_word ws zs -> forall ls,
  Forall2 permitted_lane (map word_class ws) ls ->
  Forall2 (carried (initial w) (sp w + 8)) (combine ws ls) zs ->
  Forall2 (fun wl z => arrived w (word_class (fst wl)) (snd wl) z) (combine ws ls) zs.
Proof.
  intro Fits. induction Fits as [|[k src] z ws zs (h & K & Fit) Fits IH]; intros ls Shape Packet;
    inversion Shape as [|? loc ? rest Lane Tail]; subst; [constructor|].
  inversion Packet as [|? ? ? ? First More]; subst. constructor; [|now apply IH].
  cbn [fst snd word_class] in *. destruct loc as [name|x|i]; cbn [carried fst snd word_class] in First.
  - destruct Lane as [Int _]. destruct First as (q & R & E).
    destruct k; try discriminate; destruct R as [D|[D|[D|[D|[]]]]]; inversion D; subst; reflexivity.
  - destruct Lane as [Float _]. destruct First as (q & R & E).
    destruct k; try discriminate; unfold arrived,incoming_float; rewrite R; now rewrite <- E.
  - unfold arrived,incoming_float,incoming. rewrite First. destruct k; try reflexivity; cbn [option_map]; now rewrite <- Fit,wrap_wrap.
Qed.

Definition setup rc ws := reserve (reservation ws) ++ emit_args stack_lines (Caller rc) 0 ws (locations ws) ++
  emit_args register_lines (Caller rc) 0 ws (locations ws).
Definition invoke rc ws target := setup rc ws ++ direct_lines rc false [] target.

Lemma invoke_lines rc ws target : direct_lines rc false ws target = invoke rc ws target ++ release (reservation ws).
Proof.
  destruct (caller_lines rc ws (locations ws) 0 []) as [Stack Reg].
  unfold invoke,setup,direct_lines,rfast_call,reservation. unfold locations in *.
  destruct (typed_locations ws Plan.Registers) as [[ls ns] nx]. cbn [fst snd rev app] in *.
  rewrite Stack,Reg. unfold reserve,release. cbn [typed_locations bank_locations map entry_call]. now rewrite <- !app_assoc.
Qed.

Section CallerMoves.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig)
  (rc : rctx) (u : machine).
Let s := call_machine c.

Lemma intact_homes v : stack u <= at_slot s (depth rc) -> mapped v = mapped u ->
  (forall p, stack u <= p -> bytes v p = bytes u p) -> kept_regs u v (RSP::RAX::map snd bank) ->
  sources_intact rc s u v.
Proof.
  intros Low M B G. split.
  - intros d Range. unfold contents. apply read_at_agree. intros i I. apply B. unfold at_slot in *. lia.
  - split; [exact M|]. split; [apply G; cbn; intuition discriminate|intro g; apply G; destruct g; cbn; intuition discriminate].
Qed.

Lemma home_supply t ws zs : stack u <= at_slot s (depth rc) -> bytes t = bytes u -> mapped t = mapped u ->
  kept_regs u t [RSP] -> Forall2 (readable a c lo l rc u) ws zs -> Forall2 fits_word ws zs ->
  forall j, supply a c lo l t (stack u) (Caller rc) j ws zs.
Proof.
  intros Low B M G Loads Fits. induction Fits as [|w z ws zs Fit Fits IH]; intro j; [exact I|].
  inversion Loads as [|? ? ? ? Read Rest]; subst. split; [|now apply IH].
  intros v (Map & Same & Reg). apply (from_home a c lo l rc j u w z v Read Fit).
  apply intact_homes; [exact Low|congruence|intros p P; rewrite Same by auto; now rewrite B|].
  intros r Away. rewrite Reg,G; cbn [In] in *; tauto.
Qed.

Theorem build_packet ws zs : let pop := reservation ws in
  Forall2 (readable a c lo l rc u) ws zs -> Forall2 fits_word ws zs ->
  0 <= pop <= stack_slack -> pop <= stack u -> limit s <= stack u -> stack u <= stack s ->
  stack u <= at_slot s (depth rc) ->
  (forall p, stack u - pop <= p -> p+8 <= stack u -> accessible S64 p u = true) ->
  trace a c lo l (setup rc ws) u (fun v => sources_intact rc s u v /\ stack v = stack u - pop /\
    (forall p, p < stack v \/ stack u <= p -> bytes v p = bytes u p) /\ packet ws zs v (stack v)).
Proof.
  intros pop Loads Fits Room Enough Floor High Low Map. unfold setup. fold pop.
  eapply trace_app; [exact (reserve_packet a c lo l u pop Room Enough)|]. intros t (SP & B & M & _ & G).
  rewrite <- (app_nil_r (_ ++ _)). eapply trace_app.
  { apply (transmit a c lo l t (stack u) (Caller rc) ws zs); fold s pop; try lia; try exact Fits.
    - unfold accessible. rewrite M,SP. exact Map.
    - exact (home_supply t ws zs Low B M G Loads Fits 0). }
  intros v (Map' & Reg & Same & Packet). assert (Ptr : stack v = stack t) by (apply Reg; cbn; intuition discriminate).
  rewrite B in Same. split.
  - apply intact_homes; [exact Low|congruence|intros; apply Same; auto|]. intros r Away. rewrite Reg,G; cbn [In] in *; tauto.
  - rewrite Ptr. auto.
Qed.
End CallerMoves.
