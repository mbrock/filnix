(** The adapter reads the thread's argument buffer through RBX. It
    copies the last words through RAX to the stack before it fills
    the argument registers. RSI still holds the function address. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitObject Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditEffect Amd64AuditTransfer
  Amd64AllocatedHome Amd64StaticUsesLines Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectMoves SelectPacket SelectSpill SelectInline SelectGenericWords
  SelectOutgoing SelectWire SelectReservation SelectStack SelectMixed SelectMixedWire SelectMixedSend.
From Backend Require SelectTrace SelectRuntime SelectHomes SelectStubReload SelectVariadicDepth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** Each pointer consumes two integer words. A double consumes one
    payload word and keeps all its bits, even if the caller supplied
    a pointer. Only the callee decides which words need a lower bound. *)
Inductive adapted (R : Z -> cap -> Prop) : list (class * name) -> list Values.word -> list Z -> Prop :=
| done : adapted R [] [] []
| number n k ps ys zs z : In k [W;L;Double] -> adapted R ps ys zs ->
    adapted R ((k,n)::ps) (WInt (match k with W => wrap S32 z | _ => z end)::ys) (z::zs)
| pointer n ps ys zs z lw cap : R lw cap -> adapted R ps ys zs ->
    adapted R ((P,n)::ps) (WPtr (mkPtr z cap)::ys) (z::lw::zs).

Definition channel s v w z := exists i shadow, 0 <= i < 32 /\
  In (word_class w) [W;L;Double] /\
  channel_offset (match w with Wf _ src => src end) = Some (offset shadow i) /\
  read_at S64 (bytes v) (tls s + offset shadow i) = z.

Lemma convert_cell R k j x data aux n ps ys zs : R 0 CNone ->
  SelectGenericSend.describes R k x data aux -> In j [W;L;P;Double] -> adapted R ps ys zs ->
  wrap S64 data = data -> exists y, generic_word k j x = Some y /\
    adapted R ((j,n)::ps) (y::ys) (data::match j with P => aux::zs | _ => zs end).
Proof.
  intros Zero Desc Target Tail Full. destruct k,x; cbn [SelectGenericSend.describes] in Desc; try contradiction.
  all: try destruct p as [a low]; destruct Desc as [-> Rest];
    try destruct Rest as [-> Fits]; destruct Target as [<-|[<-|[<-|[<-|[]]]]]; eexists; split; try reflexivity.
  all: try solve [now apply pointer].
  all: match goal with |- adapted _ ((?k,_)::_) _ (?z::_) =>
    pose proof (number R n k ps ys zs z ltac:(cbn; auto) Tail) as Next;
    first [exact Next | rewrite <- Fits at 1; exact Next |
      change (adapted R ((Double,n)::ps) (WInt (wrap S64 z)::ys) (z::zs)); now rewrite Full] end.
Qed.

Lemma conversion c R v ps : R 0 CNone -> Forall (fun p => In (fst p) [W;L;P;Double]) ps ->
  forall i args xs, 0 <= i -> i + Z.of_nat (List.length ps) <= 32 ->
  (List.length ps <= List.length args)%nat -> SelectGenericSend.packet_at c R v i args xs ->
  exists ys zs, convert ps args xs = Some ys /\ adapted R ps ys zs /\
    Forall2 (channel (call_machine c) v) (params i ps) zs.
Proof.
  intros Zero Types. induction Types as [|[j n] ps Kind Types IH]; intros i args xs Low High Enough Sent.
  - exists [],[]. repeat constructor.
  - destruct args as [|[k src] args]; [cbn in Enough; lia|]. destruct xs as [|x xs]; [contradiction|].
    destruct Sent as [(data & aux & [Data Aux] & Desc) Sent]. cbn [List.length] in High,Enough.
    destruct (IH (i+1) args xs ltac:(lia) ltac:(lia) ltac:(lia) Sent) as (ys & zs & Eq & Tail & Reads).
    destruct (convert_cell R k j x data aux n ps ys zs Zero Desc Kind Tail
      ltac:(rewrite <- Data; apply wrap_small,read_at_range)) as (y & Value & Given).
    exists (y::ys),(data::match j with P => aux::zs | _ => zs end). split.
    + unfold convert in *. cbn [List.length firstn map combine map2_option fst snd arg_class]. now rewrite Value,Eq.
    + split; [exact Given|]. cbn [fst] in Kind. unfold params in *. cbn [map fst Abi.indexed flat_map snd].
      destruct Kind as [<-|[<-|[<-|[<-|[]]]]]; constructor; try exact Reads.
      all: try (exists i,false; split; [lia|]; split; [cbn; auto|now split]).
      constructor; [exists i,true; split; [lia|]; split; [cbn; auto|now split]|exact Reads].
Qed.

Lemma adapter_moves s v ws zs g : Forall2 (channel s v) ws zs -> forall ls j,
  adapter_stack (map (adapter_word false) ws) ls g = emit_args stack_lines Adapter j ws ls /\
  adapter_registers (map (adapter_word false) ws) ls g = emit_args register_lines Adapter j ws ls.
Proof.
  intro Read. induction Read as [|[k src] z ws zs (i & shadow & _ & Kind & Off & _) Tail IH];
    intros [|loc ls] j; try now split.
  cbn [map adapter_word adapter_operand_of adapter_stack adapter_registers emit_args].
  destruct (IH ls (j+1)) as [-> ->]. cbn [word_class] in Kind. destruct Kind as [<-|[<-|[<-|[]]]];
    destruct loc; cbn [stack_lines register_lines load]; rewrite Off; now split.
Qed.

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

Lemma buffer_supply v t top ws zs : Forall2 (channel s v) ws zs ->
  backed c t -> get_reg S64 RBX t = tls s -> (forall x, cc s x -> bytes t x = bytes v x) ->
  limit s - stack_slack <= stack t -> top <= stack s ->
  Forall2 fits_word ws zs /\ forall j, supply a c lo l t top Adapter j ws zs.
Proof.
  intros Read Back Base Same Floor High.
  induction Read as [|[k src] z ws zs (i & shadow & Index & Kind & Off & Word) Tail [Fits IH]];
    [split; [constructor|now intros]|].
  assert (Fit : wrap S64 z = z) by (rewrite <- Word; apply wrap_small,read_at_range).
  split.
  - constructor; [|exact Fits]. cbn [word_class] in Kind. destruct Kind as [<-|[<-|[<-|[]]]]; eexists; now split.
  - intro j. split; [|apply IH]. intros u (Map & Bytes & Reg).
    assert (Read : forall name r, In (name,r) (("a",RAX)::bank) ->
      moves a c lo l u (load Adapter j (Wf k src) name) (set_reg S64 r z u)).
    { intros name r Lane. cbn [load] in *. rewrite Off.
      refine (fetch_lane v u i shadow z (name,r) Lane _ _ _ Index Word).
      - unfold backed. now rewrite Map.
      - rewrite Reg by (cbn; intuition discriminate). exact Base.
      - intros x X. pose proof (proj2 (proj2 Space x X)) as Away. fold s in Away.
        rewrite Bytes by lia. now apply Same. }
    split; [|intros; apply Read; now right].
    eapply trace_move; [exact (Read "a" RAX (or_introl eq_refl))|].
    split; [reflexivity|]. split; [reflexivity|]. split.
    + intros r Ne. apply get_set_reg_other. cbn in Ne. intuition congruence.
    + split; [reflexivity|]. rewrite get_set_reg_same by easy. exact Fit.
Qed.

(** The call overwrites the two register banks and its stack packet.
    The adapter still needs RSI for the address of the function object. *)
Definition installed u t pop := 0 <= pop <= 480 /\ pop mod 16 = 0 /\
  stack t = stack u - pop /\ mapped t = mapped u /\
  kept_regs u t (RSP::RAX::map snd bank) /\
  (forall x, x < stack t \/ stack u <= x -> bytes t x = bytes u x).

Definition receipt R ps ys zs t := adapted R ps ys zs /\ Forall2 fits_word (params 0 ps) zs /\
  packet (params 0 ps) zs t (stack t).

Theorem read_packet w md v u R f args xs g :
  let ps := fn_params f in let ws := Abi.generic_params (map fst ps) in
  let ts := map (adapter_word false) ws in let ls := fst (fst (typed_locations ws Plan.Registers)) in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  R 0 CNone -> Forall (fun p => In (fst p) [W;L;P;Double]) ps ->
  (List.length ps <= List.length args <= 32)%nat -> SelectRuntime.ready w md c ->
  pop <= stack u <= stack s -> limit s - stack_slack <= stack u - pop ->
  SelectGenericSend.packet_at c R v 0 args xs -> backed c u -> get_reg S64 RBX u = tls s ->
  (forall x, cc s x -> bytes u x = bytes v x) ->
  exists ys zs, convert ps args xs = Some ys /\ List.length ys = List.length ps /\
    trace a c lo l (reserve_stack pop ++ adapter_stack ts ls g ++ adapter_registers ts ls g) u
      (fun t => receipt R ps ys zs t /\ installed u t pop).
Proof.
  intros ps ws ts ls pop Zero Types [Enough Len] Ready Range Floor Sent Back Base Same.
  destruct (conversion c R v ps Zero Types 0 args xs ltac:(lia) ltac:(lia) Enough Sent) as (ys & zs & Eq & Given & Fetch).
  change (Forall2 (channel s v) ws zs) in Fetch. exists ys,zs. split; [exact Eq|]. split.
  { clear -Given. induction Given; cbn; congruence. }
  assert (Pop : pop = reservation ws).
  { unfold pop,SelectHomes.stack_words,reservation,typed_locations. now rewrite (classes _ 0). }
  destruct (wire_layout ws) as (_ & _ & Aligned & Positive & _). rewrite <- Pop in Aligned,Positive.
  assert (Room : pop <= 480).
  { pose proof (SelectVariadicDepth.spill_bound (map word_class ws) (form_short_regs Plan.Registers) 0 0 4
      ltac:(reflexivity) ltac:(lia)) as Bound. rewrite length_map,(Forall2_length Fetch) in Bound.
    assert (Width : (List.length zs <= 2 * List.length ps)%nat) by (clear -Given; induction Given; cbn in *; lia).
    rewrite Pop. unfold reservation,typed_locations,stack_bytes,sixteen.
    set (top := snd (fst (bank_locations _ _ _ _))) in *.
    assert ((top+1)/2 < 31) by (apply Z.div_lt_upper_bound; lia). lia. }
  unfold ts. destruct (adapter_moves _ _ _ _ g Fetch ls 0) as [-> ->].
  eapply trace_app; [exact (SelectStubReload.reserve_packet a c lo l u pop ltac:(unfold stack_slack; lia) ltac:(lia))|].
  intros b (SP & Bytes & Map & _ & Reg).
  assert (B : backed c b) by (unfold backed; now rewrite Map).
  destruct (buffer_supply v b (stack u) ws zs Fetch B ltac:(rewrite Reg; [exact Base|cbn; intuition discriminate])
    ltac:(rewrite Bytes; exact Same) ltac:(lia) ltac:(lia)) as [Fits Supply].
  rewrite <- (app_nil_r (_ ++ _)). eapply trace_app.
  { apply (transmit a c lo l b (stack u) Adapter ws zs); fold s; try lia; try exact Fits; try apply Supply.
    - unfold stack_slack. lia.
    - intros p Low High. apply (SelectTrace.stack_word _ _ _ _ _ Ready B); fold s; lia. }
  intros t (M & G & Keep & Packet). assert (Pos : stack t = stack b) by (apply G; cbn; intuition discriminate).
  split; [split; [exact Given|split; [exact Fits|now rewrite Pos]]|].
  split; [lia|]. split; [exact Aligned|]. split; [lia|]. split; [congruence|]. split.
  - intros r Ne. rewrite G,Reg; cbn [In] in *; tauto.
  - intros x X. rewrite Keep by lia. now rewrite Bytes.
Qed.
End Read.
