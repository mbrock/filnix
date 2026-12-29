(** The thunk copies each incoming argument into a full slot. It
    preserves both halves of integer arguments because one thunk
    serves both integer widths. A single uses only the low half. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Plan Layout Regs EmitThunk Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect Amd64Xmm
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64EmitIntegerLoad Amd64AuditDecodeProof
  Located Gimso SelectRep SelectFile SelectFragment SelectMoves SelectPacket SelectStack
  SelectSpill SelectStubSave SelectMixed SelectMixedWire SelectReservation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition typed_source top v (wl : Plan.word * location) z :=
  let k := word_class (fst wl) in let loc := snd wl in
  fits_word (fst wl) z /\ permitted_lane k loc /\ match loc with
  | LocXmm x => exists r, xmm_register x = Some r /\ wrap (width_of k) (xmm_bits v r) = z
  | _ => source top v loc z end.

Section Save.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.

Lemma lane_fetch v k i r : Layout.float_class k = true -> 0 <= i < 8 -> xmm_register (xmm_reg i) = Some r ->
  moves a c lo l v (from_xmm k (xmm_reg i) "a") (set_reg S64 RAX (wrap (width_of k) (xmm_bits v r)) v).
Proof.
  intros Float Range Name.
  assert (Decode : file_decode code (ins0 (Layout.xmm_move k)
    [reg (xmm_reg i);reg (reg_name "a" (match k with Single => true | _ => false end))]) =
    Some (Extra (Scalar (FromXmm (width_of k) r RAX)))).
  { assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
    destruct k; try discriminate; repeat destruct H as [H|H]; subst i; inversion Name; reflexivity. }
  unfold from_xmm,ins0 in *. do 3 eexists. split; [reflexivity|]. split.
  - eexists. split; [exact Decode|intros; discriminate].
  - intros h pc. rewrite (proj1 (scalar_progress a h pc _ _ _ Decode)). cbn [xmm_step].
    destruct k; try discriminate; unfold set_reg; cbn [width_of merge_reg];
      rewrite ?wrap_wrap,?wrap_wider by (cbn; lia); reflexivity.
Qed.

Lemma fetch_word v k src loc z : typed_source (stack s) v (Wf k src,loc) z ->
  limit s - stack_slack <= get_reg S64 RBP v ->
  moves a c lo l v (incoming_bits loc (match k with W => L | _ => k end)) (set_reg S64 RAX z v).
Proof.
  intros ((half & Kind & Fits) & Lane & Read) Floor. cbn [fst snd word_class] in *.
  destruct loc as [name|x|i].
  - exact (fetch a c lo l v (LocReg name) z Read Floor).
  - destruct Lane as (Float & i & Range & ->). destruct Read as (r & Name & <-).
    destruct k; try discriminate; now apply lane_fetch.
  - destruct k; try discriminate; try exact (fetch a c lo l v (LocStack i) z Read Floor).
    set (p := get_reg S64 RBP v + 16 + 8*i). destruct Read as (I & High & Map & Value).
    assert (Addr : effective_address (mkAddress RBP (16+8*i)) v = p).
    { change (wrap S64 (get_reg S64 RBP v + (16+8*i)) = p).
      replace (get_reg S64 RBP v + (16+8*i)) with p by (unfold p; lia).
      apply wrap_small. pose proof (get_reg_range S64 RSP s). pose proof (get_reg_range S64 RBP v).
      unfold stack,p in *. lia. }
    eapply decoded_move with (i:=ILoad S32 (mkAddress RBP (16+8*i)) RAX); [auto| | |].
    + unfold sixteen,eight. replace (16+8*i) with (-(-(16+8*i))) by lia.
      apply decode_stack_read32; [|reflexivity]. apply fits_signed_iff. unfold stack_slack in I.
      change (-2147483648 <= -(-(16+8*i)) < 2147483648). lia.
    + intros q n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
      rewrite Addr in Touch. injection Touch as <- <- <-. left. change (operand_size S32) with 4.
      pose proof (get_reg_range S64 RBP v). fold s. unfold p in *. intuition lia.
    + intro h. cbn [Amd64Step.step]. assert (Small : accessible S32 p v = true).
      { eapply all_mapped_prefix; [|exact Map]. cbn; lia. }
      fold p in Value. rewrite Addr,Small,(read_at_narrower _ S64) by (cbn; lia). rewrite Value.
      change (wrap (width true) z = z) in Fits. rewrite (zero_upper true),Fits. reflexivity.
Qed.

Lemma saves ws : forall v j ls zs, List.length ws = List.length ls ->
  Forall2 (typed_source (stack s) v) (combine ws ls) zs -> 0 <= j ->
  limit s - stack_slack <= stack v -> get_reg S64 RBP v <= stack s ->
  get_reg S64 RBP v <= stack v + stack_slack ->
  stack v + 24 + 8*(j + Z.of_nat (List.length zs)) <= get_reg S64 RBP v ->
  (forall p, stack v <= p -> p+8 <= get_reg S64 RBP v -> accessible S64 p v = true) ->
  trace a c lo l (save_mixed_words ws ls (saved_words ws j)) v (fun t => saved v t j zs).
Proof.
  induction ws as [|[k src] ws IH]; intros v j [|loc more] zs Len Inputs J Floor High Room Space Map; try discriminate;
    inversion Inputs as [|? z ? tail Head Tail]; subst.
  - cbn [save_mixed_words saved_words trace]. unfold saved. repeat split; auto.
    intros i y N. destruct i; discriminate.
  - injection Len as Len. cbn [List.length] in Space. rewrite Nat2Z.inj_succ in Space.
    assert (Zed : wrap S64 z = z).
    { destruct Head as ((h & K & F) & _). cbn [fst word_class] in F. rewrite <- F.
      apply wrap_wider. destruct k; cbn; lia. }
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
    pose proof (store a c lo l u j ltac:(lia) ltac:(change (0 <= p); lia) ltac:(change (limit s - stack_slack <= p); lia)
      ltac:(change (p+8 <= stack s); lia) (Map p (proj1 Fits) (proj2 Fits))) as Write.
    assert (Value : get_reg S64 RAX u = z) by (unfold u; rewrite get_set_reg_same by easy; exact Zed).
    rewrite Value in Write. cbn [save_mixed_words saved_words].
    eapply trace_app with (mid:=fun x => x = u); [eapply trace_move; [eapply fetch_word; [exact Head|lia]|reflexivity]|].
    intros x ->. eapply trace_app with (mid:=fun x => x = t); [eapply trace_move; [exact Write|reflexivity]|].
    intros x ->. rewrite <- (app_nil_r (save_mixed_words _ _ _)).
    eapply trace_app; [eapply (IH t (j+1) more tail Len); try assumption; try lia|].
    + clear -Tail Reg Away BP J. induction Tail; constructor; auto.
      destruct H as (Fit & LaneOK & H). split; [exact Fit|]. split; [exact LaneOK|].
      destruct x as [w [name|x|i]]; cbn [snd source] in *; [|exact H|].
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

Lemma save_packet {rt code} (a : addresses rt code) c lo l ws zs v :
  let s := call_machine c in let bp := get_reg S64 RBP v in let pop := reservation ws in
  Forall2 fits_word ws zs -> packet ws zs v (bp+16) -> pop <= stack_slack -> bp+16+pop <= stack s ->
  limit s - stack_slack <= stack v -> bp <= stack v + stack_slack ->
  stack v + 24 + 8 * Z.of_nat (List.length zs) <= bp ->
  (forall p, stack v <= p -> p+8 <= stack s -> accessible S64 p v = true) ->
  trace a c lo l (save_mixed_words ws (locations ws) (saved_words ws 0)) v (fun t => saved v t 0 zs).
Proof.
  intros s bp pop Types Packet Room High Floor Space Fit Map.
  destruct (wire_layout ws) as (_ & Assigned & _ & Pos & Range). fold pop in Pos,Range.
  pose proof (Forall2_length Assigned) as Len. rewrite length_map in Len.
  apply saves; fold s bp; try assumption; try lia; [|intros; apply Map; lia].
  assert (Above : stack v <= bp) by lia. clear Fit.
  unfold packet in Packet. remember (locations ws) as ls. clear Heqls Len. clearbody pop.
  revert ls Assigned Range Packet. induction Types as [|w z ws zs Fit Types IH]; intros ls Assigned Range Packet; [constructor|].
  inversion Assigned as [|? loc ? tail Lane More]; subst. inversion Packet as [|? ? ? ? Word Rest]; subst.
  constructor; [|apply IH; [exact More|intros; apply Range; now right|exact Rest]].
  split; [exact Fit|]. split; [exact Lane|]. destruct loc as [r|x|i]; try exact Word.
  destruct (Range i (or_introl eq_refl)). cbn [source snd]. fold bp. unfold stack_slack in *.
  split; [lia|]. split; [lia|]. split; [apply Map; lia|exact Word].
Qed.
