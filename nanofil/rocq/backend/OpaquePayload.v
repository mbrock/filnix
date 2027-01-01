(** The caller writes its auxiliary slot before the comparison. It then
    writes stack arguments or the inline packet. None of these writes
    reaches a function payload outside the caller's reserved bytes. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Located Gimso SelectRep SelectFile
  SelectFragment SelectSpill SelectFastGuard SelectFastSetup SelectFastWindow SelectFastCall SelectFootprint
  SelectTerms SelectReturn SelectDriver SelectMoves SelectPacket SelectReservation SelectMixedWire
  SelectMixedCaller SelectGenericSend SelectGenericSetup OpaqueRoute.
From Backend Require SelectImport SelectDynamicForm SelectAdapterCall SelectIndirectSetup SelectALU
  SelectMixed SelectGenericCaller SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition apart s b := forall x, b <= x < b+24 -> ~ reserved s x.
Definition intact b u v := mapped v = mapped u /\ forall x, b <= x < b+24 -> bytes v x = bytes u x.

Lemma carry b u v p : intact b u v -> b <= p <= b+16 ->
  accessible S64 p v = accessible S64 p u /\ read_at S64 (bytes v) p = read_at S64 (bytes u) p.
Proof.
  intros [Map Bytes] Range. split; [unfold accessible; now rewrite Map|].
  apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Bytes. lia.
Qed.

Lemma keep {rt code} (a:addresses rt code) b tag sig key u v : intact b u v ->
  tagged u b tag -> service a u b tag sig key -> tagged v b tag /\ service a v b tag sig key.
Proof.
  intros Same Tag Link. destruct (carry b u v (b+16) Same ltac:(lia)) as [M T].
  destruct (carry b u v (b+offset tag sig) Same ltac:(unfold offset; destruct (tag =? sig); lia)) as [A E].
  unfold tagged,service in *. now rewrite M,T,A,E.
Qed.

Lemma save rc s u d b v : slot_ok rc s u d -> apart s b -> SelectALU.unchanged u v RAX ->
  intact b u (set_bytes (write_at S64 (bytes v) (at_slot s d) b) v).
Proof.
  intros [Range _ _ _ Low _ _ _] Clear (Bytes & Map & _). split; [exact Map|].
  intros x X. specialize (Clear x X). cbn [bytes set_bytes]. unfold write_at.
  rewrite write_bytes_outside; [now rewrite Bytes|]. change (size_bytes S64) with 8%nat.
  unfold reserved,stack_slack,at_slot in *. lia.
Qed.

Lemma after_test b u v z : intact b u v -> SelectALU.unchanged v z RAX -> intact b u z.
Proof. intros [M B] (Bytes & Map & _). unfold intact. now rewrite Map,Bytes. Qed.

Lemma extend b u v z : intact b u v -> intact b v z -> intact b u z.
Proof. intros [M B] [N C]. split; [congruence|]. intros x X. now rewrite C,B. Qed.

Section Setup.
Context {rt code} (a:addresses rt code) (c:function_call) (lo:layout) (l:lconfig).
Let s := call_machine c.

(** The generic sender overwrites the inline packet. The proof uses
    the actual packet range, including the shadow cells. *)
Theorem generic rc u d off b e R args xs zs outer :
  apart s b -> exit_area rc s u -> frame rc s u -> rc_framed rc = true ->
  within outer s -> tls s = tls (call_machine outer) -> inline_space outer -> backed outer u ->
  slot (rc_cx rc) KThread = Some d -> 8 <= d <= depth rc -> slot (rc_cx rc) KAux = Some off ->
  8 <= off <= depth rc -> contents s u off = b -> wrap S64 b = b ->
  packed rc s u e R (SelectImport.buffer_args args) xs zs -> (List.length args <= 32)%nat ->
  trace a c lo l (SelectGenericSetup.setup rc args) u (fun v =>
    prepared s u v b args /\ packet_at c R v 0 (SelectImport.buffer_args args) xs /\ intact b u v).
Proof.
  intros Clear Area Frame Framed Bounds TLS Space Back Thread Range Aux Other Word Small Given Len.
  assert (N : List.length (SelectImport.buffer_args args) = List.length args) by (apply length_map).
  pose proof (run_setup a c lo l rc u d off b e R (SelectImport.buffer_args args) xs zs outer
    Area Frame Framed Bounds TLS Space Back Thread Range Aux Other Word Small Given ltac:(lia)) as Send.
  unfold prepared in Send. rewrite SelectGenericCaller.same_setup,N in Send.
  rewrite <- (app_nil_r (SelectGenericSetup.setup rc args)). eapply trace_app; [exact Send|].
  intros v [Prep Packet]. cbn [trace]. split; [exact Prep|]. split; [exact Packet|].
  destruct Prep as (M & _ & _ & _ & Bytes & _). split; [exact M|]. intros x X. apply Bytes.
  intro Hit. apply (Clear x X). right; now right.
Qed.

(** A register call can still reserve stack space for overflow arguments.
    The two final reloads restore the thread and the selected lower. *)
Definition fast_setup rc ws := SelectMixedCaller.setup rc ws ++
  slot_load (rc_cx rc) KThread "rdi" ++ slot_load (rc_cx rc) KAux "rsi".
Lemma fast_lines rc ws : SelectIndirectSetup.fast_send rc ws = fast_setup rc ws ++ [indirect_line].
Proof. unfold fast_setup,SelectIndirectSetup.fast_send,entry_call. now rewrite <- !app_assoc. Qed.

Theorem fast rc u d off b e R args xs zs :
  let ws := Abi.fast_args args in let pop := reservation ws in
  apart s b -> exit_area rc s u -> frame rc s u ->
  slot (rc_cx rc) KThread = Some d -> 8 <= d <= depth rc -> slot (rc_cx rc) KAux = Some off ->
  8 <= off <= depth rc -> contents s u off = b -> wrap S64 b = b ->
  SelectMixed.mixed rc s u e R args xs zs -> 0 <= pop <= stack_slack - 16 -> pop <= stack u ->
  limit s <= stack u -> stack u <= stack s ->
  (forall p, stack u - pop <= p -> p+8 <= stack u -> accessible S64 p u = true) ->
  trace a c lo l (fast_setup rc ws) u (fun t => intact b u t /\ get_reg S64 RSI t = b /\
    exists v, t = prepare_fast (tls s) b v /\ sources_intact rc s u v /\ stack v = stack u - pop /\
    (forall p, p < stack v \/ stack u <= p -> bytes v p = bytes u p) /\
    (pop = 0 -> bytes v = bytes u) /\ SelectMixedWire.packet ws zs v (stack v)).
Proof.
  intros ws pop Clear Area Frame Thread Bound Aux Range Word Small Mixed Room Enough Low High Access.
  unfold fast_setup. eapply trace_app; [exact (SelectIndirectSetup.argument_trace a c lo l rc u e R args xs zs
    Area Frame Mixed Room Enough Low High Access)|].
  intros v (Intact & SP & Bytes & Same & Packet). pose proof Intact as (Cells & M & BP & _).
  rewrite (proj1 Frame) in BP. unfold slot_load,with_slot. rewrite Thread,Aux.
  assert (T : contents s v d = tls s).
  { rewrite Cells by exact Bound. apply (proj2 (proj2 (proj2 (proj2 Frame)))). right. right. left. now exists d. }
  eapply trace_app with (mid:=eq (set_reg S64 RDI (tls s) v)).
  { eapply trace_move; [exact (read_saved a c lo l rc u Area v d "rdi" RDI _ Bound eq_refl BP M T)|reflexivity]. }
  intros z <-. eapply trace_move; [apply (read_saved a c lo l rc u Area (set_reg S64 RDI (tls s) v) off "rsi" RSI b Range eq_refl BP M)|].
  - change (contents s v off = b). now rewrite Cells.
  - split.
    + split; [exact M|]. intros x X. apply Bytes. specialize (Clear x X). unfold reserved in Clear. fold ws pop in SP. lia.
    + split; [now rewrite get_set_reg_same by reflexivity|]. exists v. auto 8.
Qed.
End Setup.
