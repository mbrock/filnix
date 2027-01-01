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
From Backend Require Import SelectGenericRead.
From Backend Require BufferedBase BufferedBuffer.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Read.
Context {rt code} (a : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.
Hypothesis Space : inline_space c.
Theorem read_packet public w md v u R f args xs g :
  let ps := fn_params f in let ws := Abi.generic_params (map fst ps) in
  let ts := map (adapter_word false) ws in let ls := fst (fst (typed_locations ws Plan.Registers)) in
  let pop := stack_bytes (SelectHomes.stack_words f) in
  R 0 CNone -> Forall (fun p => In (fst p) [W;L;P;Double]) ps ->
  (List.length ps <= List.length args <= 32)%nat -> BufferedBase.setup w md public c ->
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
  destruct (buffer_supply a c lo l Space v b (stack u) ws zs Fetch B ltac:(rewrite Reg; [exact Base|cbn; intuition discriminate])
    ltac:(rewrite Bytes; exact Same) ltac:(fold s; lia) ltac:(fold s; lia)) as [Fits Supply].
  rewrite <- (app_nil_r (_ ++ _)). eapply trace_app.
  { apply (transmit a c lo l b (stack u) Adapter ws zs); fold s; try lia; try exact Fits; try apply Supply.
    - unfold stack_slack. lia.
    - intros p Low High. apply (BufferedBuffer.word _ _ _ _ Ready _ _ B); fold s; lia. }
  intros t (M & G & Keep & Packet). assert (Pos : stack t = stack b) by (apply G; cbn; intuition discriminate).
  split; [split; [exact Given|split; [exact Fits|now rewrite Pos]]|].
  split; [lia|]. split; [exact Aligned|]. split; [lia|]. split; [congruence|]. split.
  - intros r Ne. rewrite G,Reg; cbn [In] in *; tauto.
  - intros x X. rewrite Keep by lia. now rewrite Bytes.
Qed.
End Read.
