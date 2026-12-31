(** The public [[fast-generic-convention|adapter]] must recover its registers when the private
    body returns. The helper and the argument copies leave those saved
    words above the private body's stack pointer. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64File Located Gimso
  SelectRep SelectStack SelectInv SelectPacket SelectOutgoing SelectGenericWords SelectRuntime SelectRetained
  SelectSnapshotLoad SelectSnapshotBank SelectSnapshotLayout SelectSnapshotPredict SelectSnapshotStage
  SelectVariadicStep SelectPromotion SelectVariadicSave SelectReturn PacketBodyCut.
From Backend Require PacketRoot ImageOrigin ProviderPushed SelectVariadicDepth.
Import ListNotations.
Local Open Scope Z_scope.

Theorem frame w md c u v y body addr h ws zs :
  let s := call_machine c in let z := prepared y body in let t := push_address z addr in
  let k := List.length (Abi.fast_params (fn_params (call_function c))) in
  PacketRoot.Generic.ready w md c -> protected s u -> tls u = tls s -> get_reg S64 RBX u = tls s ->
  borrowed_storage w (ImageOrigin.lender c) helper u v -> thread_call 0 None u v ->
  (k <= 64)%nat -> 0 <= addr < size_modulus S64 ->
  stack h = stack v - pop k -> mapped h = mapped v ->
  (forall p, p < stack h \/ stack v <= p -> bytes h p = bytes v p) ->
  (forall r, r <> RSP -> r <> RAX -> r <> R12 -> r <> R13 -> get_reg S64 r h = get_reg S64 r v) ->
  length ws = length zs -> bare y = fill bank ws zs h ->
  private_frame s t (pop k) /\ caller_pc t = addr /\ private_change s v t /\ PacketRoot.backed c t /\
  stack t mod 16 = 8 /\ mapped t = mapped v /\ (forall x, stack u <= x -> bytes t x = bytes v x).
Proof.
  intros s z t k Ready (SP & Map & Bytes & A & B & C & Reg) TLS BX Storage Call Fit Address Gap Pages Outside Keep Len Fill.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (_ & Adapter & _ & _ & _ & _ & _ & _ & Align & _ & _ & args & pl & rc & K & ro & _ & _ & Low & _ &
      (Zero & Apart & _) & _ & _ & _ & (([_ Count] & _) & _) & _).
  change (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) in Apart.
  fold s in Low,Zero,Align. pose proof (proj2 (proj2 (SelectVariadicDepth.mixed_depth _ Count))) as Bound.
  assert (Floor : limit s - stack_slack + 512 <= stack u) by (unfold stack_slack; lia).
  assert (Stable : forall p, tls s <= p <= tls s + 16 -> word_at u p = word_at s p).
  { intros p P. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Bytes. lia. }
  assert (Limit : limit u = limit s) by (unfold limit at 1; rewrite TLS; apply Stable; lia).
  destruct (ProviderPushed.pushed w md c u v y body addr k h ws zs Ready Storage Call TLS Limit BX Fit
    ltac:(fold s;lia) ltac:(fold s;lia) Gap Pages Outside Keep Len Fill)
    as (Size & Offset & Thread & End & Head & RB & Regs & Above & Mapping & Private & Upper).
  fold z t s in Size,Offset,Thread,End,Head,RB,Regs,Above,Mapping,Private,Upper.
  destruct (pop_size k Fit) as [Range Multiple].
  assert (Saved : forall p, stack u <= p <= stack s -> word_at t p = word_at u p).
  { intros p P. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Above. lia. }
  split.
  - split; [lia|]. split; [exact Multiple|]. split; [lia|]. split; [lia|].
    split; [exact Thread|]. split; [exact End|]. split.
    + rewrite Head. change (word_at v (tls s + 16) = word_at s (tls s + 16)).
      pose proof (proj2 Call) as H. change (word_at v (tls u + 16) = word_at u (tls u + 16)) in H.
      rewrite TLS in H. rewrite H. apply Stable. lia.
    + split; [exact RB|]. split; [intros r R; rewrite Regs,Reg by exact R; reflexivity|].
      unfold PacketBodyCut.saves. rewrite !Saved by lia. split; [exact A|]. split; [exact B|]. split; [exact C|].
      apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Bytes. lia.
  - split.
    + unfold caller_pc,t. rewrite pushed_stack by lia. unfold push_address.
      rewrite wrap_small by (pose proof (get_reg_range S64 RSP z); unfold stack in *;lia).
      change (read_at S64 (write_at S64 (bytes z) (stack z - 8) addr) (stack z - 8) = addr).
      rewrite read_write_at_same. now apply wrap_small.
    + split; [exact Private|]. split.
      * intros x X. rewrite Mapping, (proj1 Storage), Map; [reflexivity|].
        unfold ImageOrigin.lender. rewrite Adapter. apply PacketTransfer.physical_loan; assumption.
      * split; [|now split]. replace (stack t) with (stack s - 32 - pop k) by lia.
        rewrite Zminus_mod,(Zminus_mod (stack s) 32),Align,Multiple. reflexivity.
Qed.
Print Assumptions frame.
