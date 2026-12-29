(** The caller will need its saved registers when the function returns.
    We check that passing arguments on the stack and pushing a return
    address leave those registers' saved values intact. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64File Located Gimso
  SelectRep SelectStack SelectInv SelectPacket SelectOutgoing SelectGenericWords SelectRuntime SelectRetained
  SelectSnapshotLoad SelectSnapshotBank SelectSnapshotLayout SelectSnapshotPredict SelectSnapshotStage
  SelectVariadicStep SelectPromotion SelectPromotionRoots.
Import ListNotations.
Local Open Scope Z_scope.

Lemma pushed w md c u v y body addr k b ws zs :
  let s := call_machine c in let z := prepared y body in let t := push_address z addr in
  ready w md c -> backed c u -> borrowed_storage w c helper u v -> thread_call 0 None u v ->
  tls u = tls s -> limit u = limit s -> get_reg S64 RBX u = tls s ->
  24 <= stack u <= stack s -> limit s - stack_slack <= stack u - 24 ->
  stack (staged k v b) = stack v - pop k -> mapped (staged k v b) = mapped v ->
  (forall p, p < stack (staged k v b) \/ stack v <= p -> bytes (staged k v b) p = bytes v p) ->
  (forall r, r <> RSP -> r <> RAX -> r <> R12 -> r <> R13 -> get_reg S64 r (staged k v b) = get_reg S64 r v) ->
  length ws = length zs -> bare y = fill bank ws zs (staged k v b) ->
  8 <= stack z /\ stack t + 8 + pop k = stack u /\ tls z = tls s /\ limit t = limit s /\
  top_link s t = top_link s v /\ get_reg S64 RBX t = tls s /\
  (forall r, In r [RBP;R14;R15] -> get_reg S64 r t = get_reg S64 r u) /\
  (forall p, stack u <= p < stack s+8 -> bytes t p = bytes u p /\ mapped t p = mapped u p) /\
  mapped t = mapped v /\ private_change s v t /\ (forall p, stack u <= p -> bytes t p = bytes v p).
Proof.
  intros s z t Ready Back Borrow Call Thread Limit BX Range Floor SP Map Same Keep Len Image.
  destruct (above _ _ _ _ _ Ready Back ltac:(fold s; lia) Borrow Call) as (Pos & _ & High).
  set (h := staged k v b) in *.
  destruct (filled bank _ _ h Len) as (B & M & R). rewrite <- Image in B,M,R.
  assert (Bytes : bytes y = bytes h /\ mapped y = mapped h) by
    (destruct zs as [|a [|d [|e [|f tail]]]]; now split).
  assert (Low : 0 <= pop k <= 16) by (unfold pop; destruct (Nat.eqb _ _); lia).
  assert (Stack : stack z = stack h).
  { change (get_reg S64 RSP (bare y) = get_reg S64 RSP h). rewrite R by discriminate. apply place_other. cbn; intuition discriminate. }
  assert (Regs : forall r, In r [RBX;RBP;R14;R15] -> get_reg S64 r y = get_reg S64 r u).
  { intros r InR. change (get_reg S64 r (bare y) = get_reg S64 r u).
    rewrite R,place_other,Keep by (cbn in InR |- *; intuition congruence).
    apply (registers_kept _ _ _ _ (proj1 Call)). cbn in InR |- *; intuition congruence. }
  assert (TLS : tls z = tls s) by (unfold tls at 1; unfold z,prepared; rewrite get_set_reg_other,get_set_reg_same,wrap_small,Regs by
    (easy || apply get_reg_range || now left); exact BX).
  assert (Pages : mapped t = mapped v) by (change (mapped y = mapped v); now rewrite (proj2 Bytes)).
  assert (Unchanged : forall p, p < limit s - stack_slack \/ stack u <= p -> bytes t p = bytes v p).
  { intros p P. unfold t,push_address. rewrite wrap_small by (pose proof (get_reg_range S64 RSP z); unfold stack in *; lia).
    change (write_at S64 (bytes y) (stack z-8) addr p = bytes v p). unfold write_at.
    rewrite write_bytes_outside by (cbn; lia). rewrite (proj1 Bytes). apply Same; lia. }
  assert (Word : forall p, tls s <= p <= tls s+16 -> word_at t p = word_at v p).
  { intros p P. apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Unchanged.
    pose proof (limit_apart _ _ _ _ _ _ _ Ready (chain_nil md s s)) as Away. fold s in Away. lia. }
  split; [lia|]. split; [unfold t; rewrite pushed_stack by lia; lia|]. split; [exact TLS|]. split.
  - change (word_at t (tls z) = limit s). rewrite TLS,Word by lia.
    destruct Borrow as (_ & _ & _ & _ & _ & _ & Bound & _). fold s in Bound. rewrite Bound,<- Thread. exact Limit.
  - split; [apply Word; lia|]. split; [change (get_reg S64 RBX y = tls s); exact (eq_trans (Regs RBX (or_introl eq_refl)) BX)|]. split.
    + intros r InR. specialize (Regs r (or_intror InR)). destruct InR as [<-|[<-|[<-|[]]]]; exact Regs.
    + split; [intros p P; rewrite Unchanged,Pages by lia; now apply High|]. split; [exact Pages|].
      split; [intros p Away; rewrite Pages; split; [apply Unchanged; lia|reflexivity]|intros; apply Unchanged; lia].
Qed.
