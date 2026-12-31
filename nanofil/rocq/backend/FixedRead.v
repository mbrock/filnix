(** The [[fast-generic-convention|adapter]] reads a packet before the
    fast call exists. Its stack accesses use the public caller's loan,
    which ends just above the return word. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout EmitObject Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64File Located Gimso SelectRep SelectPacket SelectSpill SelectGenericWords
  SelectOutgoing SelectWire SelectReservation SelectStack SelectMixed SelectMixedWire SelectMixedSend
  SelectGenericRead SelectImport SelectRuntime.
From Backend Require SelectHomes SelectStubReload BufferEntry PacketTransfer BufferedOrigin.
From Backend Require FixedActivation FixedSender FixedScan.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The callee reads just its declared prefix. The buffer stores a
    double in the same bits that the conversion reads as a long. *)
Lemma convert_cells w c K ro site ys words : BufferEntry.cells w c K ro site ys words ->
  convert (fn_params (call_function c)) (buffer_args (site_args site)) (call_arguments c) = Some ys.
Proof.
  intros (_ & _ & Conv & _). rewrite <- buffered_conversion in Conv.
  unfold indirect_call_conv in Conv. cbv zeta in Conv. rewrite length_map in Conv.
  destruct (Nat.ltb _ _) eqn:E; [discriminate|].
  destruct (map2_option _ _ _) eqn:Eq; [|discriminate]. injection Conv as <- _. exact Eq.
Qed.

(** Reserve the private argument slots, copy stack words first and
    load the remaining arguments into their integer and floating registers. *)
Lemma read_packet {rt code} (a : addresses rt code) lo l w md c how u R args xs g :
  let s := call_machine c in let f := call_function c in let ps := fn_params f in
  let ws := Abi.generic_params (map fst ps) in let ts := map (adapter_word false) ws in
  let ls := fst (fst (typed_locations ws Plan.Registers)) in let pop := stack_bytes (SelectHomes.stack_words f) in
  let owner := BufferedOrigin.lender c in
  FixedActivation.fixed_ready w md c how -> R 0 CNone -> Forall (fun p => In (fst p) [W;L;P;Double]) ps ->
  (List.length ps <= List.length args <= 32)%nat -> pop <= stack u <= stack s ->
  limit s - stack_slack <= stack u - pop -> SelectGenericSend.packet_at c R s 0 args xs ->
  FixedSender.backed c u -> get_reg S64 RBX u = tls s -> (forall x, cc s x -> bytes u x = bytes s x) ->
  exists ys zs, convert ps args xs = Some ys /\ List.length ys = List.length ps /\
    trace a owner lo l (reserve_stack pop ++ adapter_stack ts ls g ++ adapter_registers ts ls g) u
      (fun t => receipt R ps ys zs t /\ installed u t pop).
Proof.
  intros s f ps ws ts ls pop owner Ready Zero Types [Enough Len] Range Floor Sent Back Base Same.
  assert (Machine : call_machine owner = s) by (unfold owner,BufferedOrigin.lender; now destruct (BufferedOrigin.buffered c)).
  assert (Space : inline_space owner).
  { unfold inline_space. rewrite Machine. exact (proj1 (proj2 (FixedSender.bounds _ _ _ _ Ready))). }
  destruct (conversion c R s ps Zero Types 0 args xs ltac:(lia) ltac:(lia) Enough Sent) as (ys & zs & Eq & Given & Fetch).
  change (Forall2 (channel s s) ws zs) in Fetch. exists ys,zs. split; [exact Eq|]. split.
  { clear -Given. induction Given; cbn; congruence. }
  assert (Pop : pop = reservation ws).
  { unfold pop,SelectHomes.stack_words,reservation,typed_locations. now rewrite (classes _ 0). }
  destruct (wire_layout ws) as (_ & _ & Aligned & Positive & _). rewrite <- Pop in Aligned,Positive.
  pose proof (FixedActivation.pop_bound f ltac:(unfold ps in *; lia)) as Room. fold pop in Room.
  unfold ts. destruct (adapter_moves _ _ _ _ g Fetch ls 0) as [-> ->].
  eapply trace_app; [exact (SelectStubReload.reserve_packet a owner lo l u pop ltac:(unfold stack_slack; lia) ltac:(lia))|].
  intros b (SP & Bytes & Map & _ & Reg).
  assert (B : backed owner b).
  { intros x X. rewrite Map,Machine. apply Back. now apply BufferedOrigin.lender_loan. }
  destruct (buffer_supply a owner lo l Space s b (stack u) ws zs ltac:(now rewrite Machine) B
    ltac:(rewrite Machine,Reg; [exact Base|cbn; intuition discriminate])
    ltac:(rewrite Machine,Bytes; exact Same) ltac:(rewrite Machine; lia) ltac:(rewrite Machine; lia)) as [Fits Supply].
  rewrite <- (app_nil_r (_ ++ _)). eapply trace_app.
  { apply (transmit a owner lo l b (stack u) Adapter ws zs); try rewrite Machine; try lia; try exact Fits; try apply Supply.
    - unfold stack_slack. lia.
    - intros p Low High. apply (FixedScan.stack_word _ _ _ _ b _ Ready); fold s; try lia.
      unfold FixedSender.backed. now rewrite Map. }
  intros t (M & G & Keep & Packet). assert (Pos : stack t = stack b) by (apply G; cbn; intuition discriminate).
  split; [split; [exact Given|split; [exact Fits|now rewrite Pos]]|].
  split; [lia|]. split; [exact Aligned|]. split; [lia|]. split; [congruence|]. split.
  - intros r Ne. rewrite G,Reg; cbn [In] in *; tauto.
  - intros x X. rewrite Keep by lia. now rewrite Bytes.
Qed.
