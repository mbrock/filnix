(** The adapter reads the thread's argument buffer through RBX. It
    copies the last words through RAX to the stack before it fills
    the argument registers. RSI still holds the function address. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitObject Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectPacket SelectSpill SelectInline SelectGenericWords
  SelectOutgoing SelectWire SelectReservation.
From Backend Require SelectTrace SelectRuntime SelectSnapshotLayout SelectHomes SelectStubReload SelectMixedBank Amd64Xmm.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Read.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.
Hypothesis Space : inline_space c.

Lemma fetch_lane v u i shadow z r : In r (("a",RAX)::bank) -> backed c u -> get_reg S64 RBX u = tls s ->
  (forall x, cc s x -> bytes u x = bytes v x) -> 0 <= i < 32 ->
  read_at S64 (bytes v) (tls s + offset shadow i) = z ->
  moves a c lo l u [ins "mov" "q" [mem (offset shadow i) "rbx";reg (reg64 (fst r))]]
    (set_reg S64 (snd r) z u).
Proof.
  intros Lane Back Base Same Index Word.
  destruct (inline_word c u shadow i Space Back Index) as (Low & High & Map & Inside).
  fold s in Low,High,Map,Inside. set (p := tls s + offset shadow i) in *.
  assert (Fits : fits_signed S32 (offset shadow i) = true).
  { apply fits_signed_iff. change (-2147483648 <= offset shadow i < 2147483648).
    unfold offset,thread_cc_inline_buffer,thread_cc_inline_aux_buffer. destruct shadow; lia. }
  assert (Addr : effective_address (mkAddress RBX (offset shadow i)) u = p).
  { change (wrap S64 (get_reg S64 RBX u + offset shadow i) = p). rewrite Base. apply wrap_small. lia. }
  eapply decoded_move with (i:=ILoad S64 (mkAddress RBX (offset shadow i)) (snd r)); [auto| | |].
  - destruct Lane as [<-|[<-|[<-|[<-|[<-|[]]]]]]; lazy -[fits_signed offset]; now rewrite Fits.
  - intros x n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. do 6 right. split; [reflexivity|].
    exists i. split; [exact Index|]. unfold p,s,offset. destruct shadow; [right|left]; ring.
  - intro h. cbn [Amd64Step.step]. rewrite Addr,Map,<- Word.
    assert (Read : read_at S64 (bytes u) p = read_at S64 (bytes v) p).
    { apply read_at_agree. intros j J. change (0 <= j < 8) in J. apply Same. now apply (proj1 (Inside (p+j) ltac:(lia))). }
    now rewrite Read.
Qed.

Lemma read_bank v ws zs g : Forall2 (fetch s v) ws zs ->
  forall rs u, incl rs bank -> (List.length zs <= List.length rs)%nat -> backed c u ->
    get_reg S64 RBX u = tls s -> (forall x, cc s x -> bytes u x = bytes v x) ->
    let ts := map (adapter_word false) ws in let ls := map loc (firstn (List.length zs) rs) in
    adapter_stack ts ls g = [] /\
    trace a c lo l (adapter_registers ts ls g) u (eq (place rs zs u)).
Proof.
  intro Fetch. induction Fetch as [|w z ws zs (i & shadow & Index & Kind & Op & Word) Tail IH];
    intros rs u Sub Fits Back Base Same ts ls.
  - destruct rs; now split.
  - destruct rs as [|r rs]; [cbn in Fits; lia|]. pose proof (Sub r (or_introl eq_refl)) as Lane.
    set (t := set_reg S64 (snd r) z u).
    assert (B : get_reg S64 RBX t = tls s) by (destruct Lane as [<-|[<-|[<-|[<-|[]]]]]; exact Base).
    destruct (IH rs t ltac:(intros q Q; apply Sub; now right) ltac:(cbn in Fits; lia) Back B Same) as [Stack Run].
    destruct (fetch_lane v u i shadow z r (or_intror Lane) Back Base Same Index Word) as (op & suf & args & Eq & Safe & Step).
    injection Eq as <- <- <-. unfold ts,ls. cbn [map firstn List.length loc]. rewrite Op.
    destruct Kind as [K|K]; rewrite K; split; try exact Stack.
    all: split; [exact Safe|]; intros h pc; exists t; split; [apply Step|exact Run].
Qed.

Lemma spill w md v ws zs g : SelectRuntime.ready w md c -> Forall2 (fetch s v) ws zs ->
  forall i u, backed c u -> get_reg S64 RBX u = tls s -> (forall x, cc s x -> bytes u x = bytes v x) ->
  0 <= i -> 8*i + 8*Z.of_nat (List.length zs) <= 480 -> limit s - stack_slack <= stack u ->
  stack u + 8*i + 8*Z.of_nat (List.length zs) <= stack s ->
  trace a c lo l (adapter_stack (map (adapter_word false) ws) (slots_from i zs) g) u (fun t =>
    mapped t = mapped u /\ (forall r, r <> RAX -> get_reg S64 r t = get_reg S64 r u) /\
    (forall x, x < stack u+8*i \/ stack u+8*i+8*Z.of_nat (List.length zs) <= x -> bytes t x = bytes u x) /\
    stack_values t (stack u+8*i) zs).
Proof.
  intros Ready Fetch. induction Fetch as [|op z ws zs (j & shadow & J & Kind & Op & Word) Tail IH];
    intros i u Back Base Same Low Size Floor High; [repeat split; auto|].
  cbn [List.length] in Size,High. set (p := stack u + 8*i).
  set (r := set_reg S64 RAX z u). set (t := set_bytes (write_at S64 (bytes u) p z) r).
  assert (Move : moves a c lo l u [ins "mov" "q" [mem (offset shadow j) "rbx";reg "rax"]] r)
    by exact (fetch_lane v u j shadow z ("a",RAX) (or_introl eq_refl) Back Base Same J Word).
  assert (SP : stack r = stack u) by reflexivity.
  pose proof (get_reg_range S64 RSP u) as Range. fold (stack u) in Range.
  pose proof (write_argument a c lo l r (8*i) ltac:(unfold stack_slack; lia) ltac:(lia) ltac:(fold s; lia) ltac:(fold s; lia)
    (SelectTrace.stack_word w md c r (stack r+8*i) Ready Back ltac:(fold s; lia) ltac:(fold s; lia))) as Store.
  assert (Value : get_reg S64 RAX r = z).
  { unfold r. rewrite get_set_reg_same by reflexivity. rewrite <- Word. apply wrap_small,read_at_range. }
  rewrite Value,SP in Store.
  assert (Outside : forall x, x < p \/ p+8 <= x -> bytes t x = bytes u x).
  { intros x Away. apply write_bytes_outside. exact Away. }
  assert (Stable : forall x, cc s x -> bytes t x = bytes v x).
  { intros x X. pose proof (proj2 (proj2 Space x X)) as A. fold s in A. rewrite Outside by (unfold p; lia). now apply Same. }
  assert (Pos : stack t = stack u) by reflexivity.
  specialize (IH (i+1) t Back Base Stable ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  cbn [map slots_from adapter_stack]. rewrite Op.
  assert (Load : adapter_load (word_class op) (AoMem (offset shadow j) "rbx") g =
    [ins "mov" "q" [mem (offset shadow j) "rbx";reg "rax"]]) by (destruct Kind as [->| ->]; reflexivity).
  rewrite Load.
  rewrite <- app_assoc. eapply trace_app with (mid:=eq r); [eapply trace_move; [exact Move|reflexivity]|].
  intros z0 <-. eapply trace_app with (mid:=eq t); [eapply trace_move; [exact Store|reflexivity]|].
  intros y <-. rewrite <- (app_nil_r (adapter_stack _ _ _)). eapply trace_app; [exact IH|].
  intros out (Map & Reg & Keep & Words). rewrite Pos in Keep,Words. split; [exact Map|]. split.
  - intros q Ne. rewrite Reg by assumption. unfold t,r. cbn [set_bytes]. now apply get_set_reg_other.
  - split.
    + intros x Away. cbn [List.length] in Away. unfold p in *. rewrite Keep by lia. apply Outside. lia.
    + split.
      * transitivity (read_at S64 (bytes t) p).
        -- apply read_at_agree. intros k K. change (0 <= k < 8) in K. apply Keep. unfold p. lia.
        -- unfold t. cbn [set_bytes bytes]. rewrite read_write_at_same,<- Word. apply wrap_small,read_at_range.
      * replace (p+8) with (stack u+8*(i+1)) by (unfold p; ring). exact Words.
Qed.

(** The stack packet sits immediately below saved RBX. Only RAX and
    the stack pointer change before the register loads begin. *)
Definition installed u t pop zs :=
  8 * Z.of_nat (List.length (skipn 4 zs)) <= pop <= 480 /\ pop mod 16 = 0 /\
  stack t = stack u - pop /\ mapped t = mapped u /\
  (forall r, r <> RAX -> r <> RSP -> r <> RDX -> r <> RCX -> get_reg S64 r t = get_reg S64 r u) /\
  (forall x, x < stack t \/ stack u <= x -> bytes t x = bytes u x) /\
  stack_values t (stack t) (skipn 4 zs).

Theorem read_packet w md v u R f args xs g :
  let ps := fn_params f in let ws := Abi.generic_params (map fst ps) in
  let ts := map (adapter_word false) ws in let ls := fst (fst (typed_locations ws Plan.Registers)) in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  R 0 CNone -> Forall (fun p => In (fst p) [W;L;P]) ps ->
  (List.length ps <= List.length args <= 32)%nat -> SelectRuntime.ready w md c ->
  pop <= stack u <= stack s -> limit s - stack_slack <= stack u - pop ->
  SelectGenericSend.packet_at c R v 0 args xs -> backed c u -> get_reg S64 RBX u = tls s ->
  (forall x, cc s x -> bytes u x = bytes v x) ->
  exists ys zs, convert ps args xs = Some ys /\ delivered R ps ys zs /\ Forall2 (fetch s v) ws zs /\
    trace a c lo l (reserve_stack pop ++ adapter_stack ts ls g ++ adapter_registers ts ls g) u
      (fun out => exists t, installed u t pop zs /\ out = place bank zs t).
Proof.
  intros ps ws ts ls pop Zero Types [Enough Len] Ready Range Floor Sent Back Base Same.
  destruct (converted c R v ps Zero Types 0 args xs ltac:(lia) ltac:(lia) Enough Sent) as (ys & zs & Eq & Given & Fetch).
  change (Forall2 (fetch s v) ws zs) in Fetch.
  exists ys,zs. split; [exact Eq|]. split; [exact Given|]. split; [exact Fetch|].
  pose proof (Forall2_length Fetch) as Size.
  assert (Width : (List.length zs <= 2 * List.length ps)%nat) by (clear -Given; induction Given; cbn in *; lia).
  assert (Int : Forall (fun op => float_class (word_class op) = false) ws).
  { clear -Fetch. induction Fetch as [|op z xs zs (_ & _ & _ & K & _) Tail IH]; constructor; [destruct K as [->| ->]; reflexivity|exact IH]. }
  assert (Pop : pop = reservation ws).
  { unfold pop,SelectHomes.stack_words,reservation,typed_locations. now rewrite (classes _ 0). }
  destruct (reservation_size _ Int) as (Amount & Aligned & Positive & _).
  rewrite <- Pop in Amount,Aligned,Positive. rewrite Size in Amount.
  assert (Room : 8 * Z.of_nat (List.length (skipn 4 zs)) <= pop <= 480).
  { rewrite length_skipn. pose proof (Z.div_mod (Z.of_nat (List.length zs-4)+1) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (Z.of_nat (List.length zs-4)+1) 2 ltac:(lia)). lia. }
  assert (Locs : ls = map loc (firstn (List.length zs) bank) ++ slots_from 0 (skipn 4 zs)).
  { exact (wire_locations (map word_class ws) zs ltac:(now rewrite length_map) ltac:(now apply Forall_map) bank 0). }
  assert (T : List.length ts = List.length zs) by (unfold ts; now rewrite length_map).
  rewrite Locs,(SelectSnapshotLayout.stack_part _ _ _ _ _ T),(SelectSnapshotLayout.partition _ _ _ _ _ T).
  2: { clear. generalize (skipn 4 zs) 0. intros vs. induction vs; intros i x H; [contradiction|].
       destruct H as [<-|H]; [eexists; reflexivity|now apply (IHvs (i+1))]. }
  assert (Parts : Forall2 (fetch s v) (firstn 4 ws) (firstn 4 zs) /\ Forall2 (fetch s v) (skipn 4 ws) (skipn 4 zs)).
  { clear -Fetch. generalize 4%nat. induction Fetch as [|op z ws zs Word Tail IH]; intros [|k]; cbn [firstn skipn];
      try solve [split; constructor; auto]. destruct (IH k). split; [now constructor|assumption]. }
  unfold ts. rewrite skipn_map,firstn_map. change (List.length bank) with 4%nat.
  eapply trace_app; [exact (SelectStubReload.reserve_packet a c lo l u pop ltac:(unfold stack_slack; lia) ltac:(lia))|].
  intros b (SP & Bytes & Map & _ & Reg).
  assert (B : backed c b) by (unfold backed; now rewrite Map).
  eapply trace_app; [exact (spill w md v _ _ g Ready (proj2 Parts) 0 b B ltac:(rewrite Reg; [exact Base|cbn; intuition discriminate])
    ltac:(rewrite Bytes; exact Same) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))|].
  intros t (Mapped & Keep & Out & Stack). rewrite Z.mul_0_r,Z.add_0_r in Out,Stack.
  assert (Pos : stack t = stack b) by (apply Keep; discriminate).
  assert (Init : installed u t pop zs).
  { split; [exact Room|]. split; [exact Aligned|]. split; [lia|]. split; [congruence|]. split.
    - intros r A P D C. rewrite Keep,Reg; cbn; intuition congruence.
    - split; [intros x X; rewrite Out by lia; now rewrite Bytes|now rewrite Pos]. }
  assert (Fresh : forall x, cc s x -> bytes t x = bytes v x).
  { intros x X. pose proof (proj2 (proj2 Space x X)) as A. fold s in A. rewrite Out by lia. rewrite Bytes. now apply Same. }
  destruct (read_bank v _ _ g (proj1 Parts) bank t (incl_refl _) ltac:(rewrite length_firstn; apply Nat.le_min_l)
    ltac:(unfold backed; now rewrite Mapped) ltac:(rewrite Keep,Reg; cbn; intuition congruence) Fresh) as [_ Run].
  rewrite length_firstn in Run. replace (firstn (Nat.min 4 (List.length zs)) bank) with (firstn (List.length zs) bank) in Run
    by (destruct (List.length zs) as [|[|[|[|[|j]]]]]; reflexivity).
  rewrite <- (app_nil_r (adapter_registers _ _ _)). eapply trace_app; [exact Run|]. intros out <-.
  exists t. split; [exact Init|]. destruct zs as [|x [|y [|z [|q tail]]]]; reflexivity.
Qed.
(** A pointer followed by a double occupies three registers. The
    adapter takes the bits of the double from the second payload
    even when the caller put a pointer in that cell. *)
Definition mixed R (ps : list (class * name)) ys (t : machine) := exists p d z lw cap bits,
  ps = [(P,p);(Double,d)] /\ ys = [WPtr (mkPtr z cap);WInt bits] /\
  get_reg S64 RDX t = z /\ get_reg S64 RCX t = lw /\ R lw cap /\ wrap S64 (xmm_bits t XMM0) = bits.

Definition receipt R v ps ys zs t :=
  (delivered R ps ys zs /\ Forall2 (fetch s v) (params 0 ps) zs) \/
  (zs = [] /\ mixed R ps ys t).

Lemma read_mixed v u (R : Z -> cap -> Prop) ps args xs g :
  let ws := Abi.generic_params (map (@fst class name) ps) in
  let ts := map (adapter_word false) ws in let ls := fst (fst (typed_locations ws Plan.Registers)) in
  R 0 CNone -> map fst ps = [P;Double] -> (List.length ps <= List.length args)%nat ->
  SelectGenericSend.packet_at c R v 0 args xs -> backed c u -> get_reg S64 RBX u = tls s ->
  (forall x, cc s x -> bytes u x = bytes v x) ->
  exists ys, convert ps args xs = Some ys /\
    trace a c lo l (adapter_stack ts ls g ++ adapter_registers ts ls g) u
      (fun t => mixed R ps ys t /\ installed u t 0 []).
Proof.
  intros ws ts ls Zero Shape Len Sent Back Base Same.
  destruct ps as [|[k p] [|[j d] [|q ps]]]; try discriminate. injection Shape as -> ->.
  destruct args as [|[i src] [|[m arg] args]]; try (cbn in Len; lia).
  destruct xs as [|x [|y xs]]; [contradiction|now destruct Sent|].
  destruct Sent as [(z & lw & [Data Low] & Desc) [(bits & aux & [Bits _] & Second) _]].
  assert (Pointer : exists cap, generic_word i P x = Some (WPtr (mkPtr z cap)) /\ R lw cap).
  { destruct i,x; cbn [SelectGenericSend.describes] in Desc; try contradiction.
    1,2: destruct Desc as [-> [-> _]]; now exists CNone.
    destruct p0 as [val cap]. destruct Desc as [-> Root]. now exists cap. }
  destruct Pointer as (cap & First & Root).
  assert (Number : generic_word m Double y = Some (WInt (wrap S64 bits))).
  { destruct m,y; cbn [SelectGenericSend.describes] in Second; try contradiction;
      destruct Second as [-> _]; reflexivity. }
  exists [WPtr (mkPtr z cap);WInt (wrap S64 bits)]. split.
  - unfold convert. cbn [List.length firstn map combine map2_option fst snd arg_class].
    rewrite First,Number. now destruct args,xs.
  - set (b := set_reg S64 RDX z u). set (e := set_reg S64 RCX lw b). set (f := set_reg S64 RAX bits e).
    assert (Fit : wrap S64 bits = bits) by (rewrite <- Bits; apply wrap_small,read_at_range).
    change (adapter_stack ts ls g ++ adapter_registers ts ls g) with
      ([ins "mov" "q" [mem (offset false 0) "rbx";reg "rdx"]] ++
       [ins "mov" "q" [mem (offset true 0) "rbx";reg "rcx"]] ++
       [ins "mov" "q" [mem (offset false 1) "rbx";reg "rax"]] ++ to_xmm Double "a" (xmm_reg 0)).
    eapply trace_app with (mid:=eq b); [eapply trace_move; [exact (fetch_lane v u 0 false z ("d",RDX) ltac:(cbn; auto) Back Base Same ltac:(lia) Data)|reflexivity]|]. intros b' <-.
    eapply trace_app with (mid:=eq e); [eapply trace_move; [exact (fetch_lane v b 0 true lw ("c",RCX) ltac:(cbn; auto) Back Base Same ltac:(lia) Low)|reflexivity]|]. intros e' <-.
    eapply trace_app with (mid:=eq f); [eapply trace_move; [exact (fetch_lane v e 1 false bits ("a",RAX) (or_introl eq_refl) Back Base Same ltac:(lia) Bits)|reflexivity]|]. intros f' <-.
    eapply trace_move; [exact (SelectMixedBank.to_lane a c lo l f Double 0 XMM0 bits eq_refl ltac:(lia) eq_refl Fit ltac:(unfold f; rewrite get_set_reg_same by easy; exact Fit))|].
    split.
    + exists p,d,z,lw,cap,(wrap S64 bits). split; [reflexivity|]. split; [reflexivity|].
      split; [change (wrap S64 (wrap S64 z) = z); rewrite wrap_wrap,<- Data; apply wrap_small,read_at_range|].
      split; [change (wrap S64 (wrap S64 lw) = lw); rewrite wrap_wrap,<- Low; apply wrap_small,read_at_range|].
      split; [exact Root|]. change (wrap S64 (wrap S64 bits) = wrap S64 bits). apply wrap_wrap.
    + split; [cbn; lia|]. split; [reflexivity|]. split; [now rewrite Z.sub_0_r|]. split; [reflexivity|].
      split; [intros r A S D C; destruct r; congruence || reflexivity|now split].
Qed.
End Read.
