(** The thunk saves each argument before it calls the [[getter]].
    It reads the first four words from registers and the rest from
    the caller's stack. The saves grow downwards, away from both
    the incoming packet and the slot for the function object. *)

From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Layout Regs EmitObject EmitThunk Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64AuditEffect
  Amd64AuditRegisters Amd64AuditTransfer Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64EmitStack
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectPacket SelectSpill SelectOutgoing SelectReservation
  Amd64AuditDecodeProof SelectStack SelectWire SelectTransmit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition source top v loc z := match loc with
  | LocReg name => exists r, In (name,r) bank /\ get_reg S64 r v = z
  | LocStack i => let p := get_reg S64 RBP v + 16 + 8*i in
      0 <= i <= stack_slack /\ p+8 <= top /\ accessible S64 p v = true /\ read_at S64 (bytes v) p = z
  | _ => False end.

Section Save.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.

Lemma fetch v loc z : source (stack s) v loc z -> limit s - stack_slack <= get_reg S64 RBP v ->
  moves a c lo l v (incoming_bits loc L) (set_reg S64 RAX z v).
Proof.
  destruct loc as [name|x|i]; cbn [source]; try contradiction.
  - intros (r & Lane & <-) _. destruct Lane as [H|[H|[H|[H|[]]]]]; injection H as <- <-;
      (eapply decoded_move; [auto|reflexivity|intros; discriminate|reflexivity]).
  - set (p := get_reg S64 RBP v + 16 + 8*i). intros (I & High & Map & Value) Floor.
    assert (Addr : effective_address (mkAddress RBP (16+8*i)) v = p).
    { change (wrap S64 (get_reg S64 RBP v + (16+8*i)) = p).
      replace (get_reg S64 RBP v + (16+8*i)) with p by (unfold p; lia).
      apply wrap_small. pose proof (get_reg_range S64 RSP s). pose proof (get_reg_range S64 RBP v).
      unfold stack,p in *. lia. }
    eapply decoded_move with (i:=ILoad S64 (mkAddress RBP (16+8*i)) RAX); [auto| | |].
    + unfold sixteen,eight. replace (16+8*i) with (-(-(16+8*i))) by lia.
      apply decode_stack_load; [|reflexivity]. apply fits_signed_iff. unfold stack_slack in I.
      change (-2147483648 <= -(-(16+8*i)) < 2147483648). lia.
    + intros q n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
      rewrite Addr in Touch. injection Touch as <- <- <-. left. change (operand_size S64) with 8.
      pose proof (get_reg_range S64 RBP v). fold s. unfold p in *. intuition lia.
    + intro h. cbn [Amd64Step.step]. now rewrite Addr,Map,Value.
Qed.

Lemma store v j : let p := get_reg S64 RBP v - 32 - 8*j in
  0 <= j <= stack_slack -> 0 <= p -> limit s - stack_slack <= p -> p+8 <= stack s ->
  accessible S64 p v = true ->
  moves a c lo l v [ins "mov" "q" [reg "rax";Layout.mem (-32-8*j) "rbp"]]
    (set_bytes (write_at S64 (bytes v) p (get_reg S64 RAX v)) v).
Proof.
  intros p J Low Floor High Map.
  assert (Addr : effective_address (mkAddress RBP (-32-8*j)) v = p).
  { change (wrap S64 (get_reg S64 RBP v + (-32-8*j)) = p).
    replace (get_reg S64 RBP v + (-32-8*j)) with p by (unfold p; lia).
    apply wrap_small. pose proof (get_reg_range S64 RSP s). unfold stack in *. lia. }
  eapply decoded_move with (i:=IStore S64 RAX (mkAddress RBP (-32-8*j))); [auto| | |].
  - replace (-32-8*j) with (-(32+8*j)) by lia. apply decode_stack_store; [|reflexivity].
    apply fits_signed_iff. unfold stack_slack in J. change (-2147483648 <= -(32+8*j) < 2147483648). lia.
  - intros q n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. left. change (operand_size S64) with 8. fold s. intuition lia.
  - intro h. cbn [Amd64Step.step]. now rewrite Addr,Map.
Qed.

Definition saved v t j zs := let bp := get_reg S64 RBP v in
  mapped t = mapped v /\ (forall r, r <> RAX -> get_reg S64 r t = get_reg S64 r v) /\
  (forall p, p < stack v \/ bp - 24 - 8*j <= p -> bytes t p = bytes v p) /\
  forall i z, nth_error zs i = Some z -> read_at S64 (bytes t) (bp - 32 - 8*(j+Z.of_nat i)) = z.

Lemma saves ws : Forall (fun w => word_class w = W \/ word_class w = L) ws ->
  forall v j ls zs, List.length ws = List.length zs -> Forall2 (source (stack s) v) ls zs ->
  Forall (fun z => wrap S64 z = z) zs -> 0 <= j ->
  limit s - stack_slack <= stack v -> get_reg S64 RBP v <= stack s ->
  get_reg S64 RBP v <= stack v + stack_slack ->
  stack v + 24 + 8*(j + Z.of_nat (List.length zs)) <= get_reg S64 RBP v ->
  (forall p, stack v <= p -> p+8 <= get_reg S64 RBP v -> accessible S64 p v = true) ->
  trace a c lo l (save_mixed_words ws ls (saved_words ws j)) v (fun t => saved v t j zs).
Proof.
  intro Types. induction Types as [|[k src] ws Kind Types IH]; intros v j ls [|z zs] Len Inputs Wide J Floor High Room Space Map; try discriminate.
  - inversion Inputs. cbn [save_mixed_words saved_words trace]. unfold saved. repeat split; auto.
    intros i y N. destruct i; discriminate.
  - injection Len as Len. inversion Inputs as [|loc ? more ? Head Tail]; subst.
    inversion Wide as [|? ? Zed Rest]; subst. cbn [List.length] in Space. rewrite Nat2Z.inj_succ in Space.
    set (p := get_reg S64 RBP v - 32 - 8*j).
    assert (Fits : stack v <= p /\ p+8 <= get_reg S64 RBP v) by (unfold p; lia).
    set (u := set_reg S64 RAX z v). set (t := set_bytes (write_at S64 (bytes v) p z) u).
    assert (Reg : forall r, r <> RAX -> get_reg S64 r t = get_reg S64 r v).
    { intros r Ne. change (get_reg S64 r u = get_reg S64 r v). now apply get_set_reg_other. }
    assert (Away : forall q, q < p \/ p+8 <= q -> bytes t q = bytes v q).
    { intros q Q. apply write_bytes_outside. exact Q. }
    assert (Stack : stack t = stack v) by reflexivity.
    assert (BP : get_reg S64 RBP t = get_reg S64 RBP v) by reflexivity.
    assert (Low : 0 <= stack v) by apply get_reg_range.
    pose proof (store u j ltac:(lia) ltac:(change (0 <= p); lia) ltac:(change (limit s - stack_slack <= p); lia)
      ltac:(change (p+8 <= stack s); lia) (Map p (proj1 Fits) (proj2 Fits))) as Write.
    assert (Value : get_reg S64 RAX u = z) by (unfold u; rewrite get_set_reg_same by easy; exact Zed).
    rewrite Value in Write. cbn [save_mixed_words saved_words].
    replace (match k with W => L | _ => k end) with L by (cbn [word_class] in Kind; destruct Kind as [->| ->]; reflexivity).
    eapply trace_app with (mid:=fun x => x = u); [eapply trace_move; [apply fetch; [exact Head|lia]|reflexivity]|].
    intros x ->. eapply trace_app with (mid:=fun x => x = t); [eapply trace_move; [exact Write|reflexivity]|].
    intros x ->. rewrite <- (app_nil_r (save_mixed_words _ _ _)).
    eapply trace_app; [eapply (IH t (j+1) more zs Len); try assumption; try lia|].
    + clear -Tail Reg Away BP J. induction Tail; constructor; auto.
      destruct x as [name|x|i]; cbn [source] in *; try contradiction.
      * destruct H as (r & Lane & Word). exists r. split; [exact Lane|]. rewrite Reg; [exact Word|].
        destruct Lane as [E|[E|[E|[E|[]]]]]; inversion E; discriminate.
      * rewrite BP. destruct H as (I & Bound & Access & Read). split; [exact I|]. split; [exact Bound|].
        split; [exact Access|]. rewrite <- Read. apply read_at_agree. intros n N. apply Away. unfold p. lia.
    + intros out (M & R & Bytes & Words). cbn [trace]. unfold saved. split; [exact M|].
      split; [intros; now rewrite R,Reg by assumption|]. split.
      * intros q Q. rewrite Bytes by (rewrite BP,Stack; lia). apply Away. unfold p. lia.
      * intros [|i] y N.
        -- injection N as <-. rewrite Z.add_0_r. fold p. rewrite (read_at_agree S64 (bytes out) (bytes t) p).
           ++ unfold t. cbn [set_bytes bytes]. now rewrite read_write_at_same.
           ++ intros n B. apply Bytes. rewrite BP. unfold p. lia.
        -- specialize (Words i y N). rewrite BP in Words. rewrite Nat2Z.inj_succ.
           replace (j + Z.succ (Z.of_nat i)) with (j+1+Z.of_nat i) by lia. exact Words.
Qed.
End Save.

Lemma bank_sources top v rs zs before : incl rs bank -> NoDup (map snd rs) ->
  Forall (fun z => wrap S64 z = z) zs ->
  (forall r, In r rs -> get_reg S64 (snd r) v = get_reg S64 (snd r) (place rs zs before)) ->
  Forall2 (source top v) (map loc (firstn (List.length zs) rs)) (firstn (List.length rs) zs).
Proof.
  revert zs before. induction rs as [|[name r] rs IH]; intros [|z zs] before Sub Unique Wide Read; constructor.
  - exists r. split; [apply Sub; now left|]. inversion Unique. inversion Wide.
    specialize (Read (name,r) (or_introl eq_refl)). cbn [place snd] in Read.
    rewrite Read,place_other by assumption. now rewrite get_set_reg_same by easy.
  - inversion Unique. inversion Wide. eapply IH with (before:=set_reg S64 r z before); try assumption.
    + intros q Q. apply Sub. now right.
    + intros q Q. exact (Read q (or_intror Q)).
Qed.

Lemma stack_sources top v zs i : 0 <= i -> i + Z.of_nat (List.length zs) <= stack_slack ->
  get_reg S64 RBP v + 16 + 8*(i + Z.of_nat (List.length zs)) <= top ->
  (forall p, get_reg S64 RBP v + 16 <= p -> p+8 <= top -> accessible S64 p v = true) ->
  stack_values v (get_reg S64 RBP v + 16 + 8*i) zs -> Forall2 (source top v) (slots_from i zs) zs.
Proof.
  revert i. induction zs as [|z zs IH]; intros i Pos Size High Map Values; constructor;
    cbn [List.length] in Size,High; rewrite Nat2Z.inj_succ in Size,High; destruct Values as [Word More].
  - cbn [source]. split; [lia|]. split; [lia|]. split; [apply Map; lia|exact Word].
  - apply IH; try lia; [exact Map|].
    replace (get_reg S64 RBP v + 16 + 8*(i+1)) with (get_reg S64 RBP v + 16 + 8*i + 8) by lia. exact More.
Qed.

(** The caller has already reserved space for every argument after
    the fourth. The thunk reads those words above its frame pointer
    and writes their copies below it. *)
Theorem save_packet {rt code} (a : addresses rt code) c lo l ws zs v before :
  let s := call_machine c in let bp := get_reg S64 RBP v in let pop := reservation ws in
  Forall (fun w => word_class w = W \/ word_class w = L) ws -> List.length ws = List.length zs ->
  Forall (fun z => wrap S64 z = z) zs ->
  (forall r, In r bank -> get_reg S64 (snd r) v = get_reg S64 (snd r) (place bank zs before)) ->
  stack_values v (bp+16) (skipn 4 zs) -> bp+16+pop <= stack s ->
  limit s - stack_slack <= stack v -> bp <= stack v + stack_slack ->
  stack v + 24 + 8 * Z.of_nat (List.length zs) <= bp ->
  (forall p, stack v <= p -> p+8 <= stack s -> accessible S64 p v = true) ->
  trace a c lo l (save_mixed_words ws (fst (fst (typed_locations ws Plan.Registers))) (saved_words ws 0)) v
    (fun t => saved v t 0 zs).
Proof.
  intros s bp pop Types Len Wide Read Values High Floor Room Fit Map.
  assert (Ints : Forall (fun w => float_class (word_class w) = false) ws).
  { eapply Forall_impl; [|exact Types]. intros w [->| ->]; reflexivity. }
  destruct (reservation_size _ Ints) as (Count & _ & Pos & _). fold pop in Count,Pos. rewrite Len in Count.
  assert (Extra : 8 * Z.of_nat (List.length (skipn 4 zs)) <= pop).
  { rewrite length_skipn. set (n := Z.of_nat (List.length zs - 4)) in *.
    pose proof (Z.div_mod (n+1) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (n+1) 2 ltac:(lia)). lia. }
  unfold bp in *. apply saves; fold s; try assumption; try lia; [|intros; apply Map; lia].
  unfold typed_locations. change (form_short_regs Plan.Registers) with (map fst bank).
  rewrite (wire_locations (map word_class ws) zs ltac:(now rewrite length_map) ltac:(now apply Forall_map) bank 0).
  rewrite <- (firstn_skipn 4 zs) at 3. apply Forall2_app.
  - eapply bank_sources; [apply incl_refl|repeat constructor; cbn; intuition discriminate|exact Wide|exact Read].
  - apply stack_sources; [lia|rewrite length_skipn; lia|lia|intros; apply Map; lia|now rewrite Z.mul_0_r,Z.add_0_r].
Qed.
