(** The caller checks the byte count before it reads a generic result.
    A one-word result satisfies every scalar or pointer destination.
    The caller reloads its thread pointer because the body may have
    used RSI as a scratch register. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditEffect Amd64AuditDecodeProof Amd64AllocatedHome Amd64StaticUsesLines Amd64File Amd64EmitStack
  Located Gimso SelectRep SelectFile SelectStack SelectFragment SelectMoves SelectReturn SelectCall
  SelectPanic SelectInline SelectSpanGuard SelectSpill.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Caller.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout) (l : lconfig).
Let s := call_machine c.

Definition checked v h h' := set_flags h' (binary_flags BCmp S64 8 8)
  (set_reg S64 RSI (tls s) (tested h v)).

Lemma result_size {functions : FileCall.table} rc parent v pc exc retok dst tail :
  rc_framed rc = true -> exit_area rc parent v -> within c parent ->
  frame rc parent v -> tls parent = tls s ->
  get_reg S64 RAX v = 0 -> get_reg S64 RDX v = 8 -> label_pc code retok = Some dst ->
  fragment (FileCall.result functions) a c ge lo
    (fun t next u => t = Some (Named retok) /\ next = l /\ exists h h', u = checked v h h')
    ([ins "test" "b" [imm 1;reg "al"];ins0 "jnz" [sym exc]] ++ slot_load (rc_cx rc) KThread "rsi" ++
     ins "cmp" "q" [imm 8;reg "rdx"] :: ins0 "jae" [sym retok] :: tail) pc l v.
Proof.
  intros Framed Area [High Limit] [BP [_ [_ [_ Words]]]] TLS Clear Size Label. apply result_test; [now apply clear_bit|]. intro h.
  destruct (exit_link _ _ _ Area Framed) as [_ (d & Slot & Range)].
  unfold slot_load,with_slot. rewrite Slot.
  assert (Thread : contents parent v d = tls s) by (rewrite <- TLS; apply Words; right; right; left; now exists d).
  pose proof (exit_low _ _ _ Area) as Low. pose proof (exit_limit _ _ _ Area) as Floor.
  assert (Addr : effective_address (mkAddress RBP (-d)) (tested h v) = at_slot parent d).
  { change (wrap S64 (get_reg S64 RBP v + -d) = at_slot parent d). pose proof (get_reg_range S64 RBP v).
    rewrite BP,wrap_small; unfold at_slot; lia. }
  assert (Load : moves a c lo l (tested h v) [ins "mov" "q" [Layout.mem (-d) "rbp";reg "rsi"]]
    (set_reg S64 RSI (tls s) (tested h v))).
  { eapply decoded_move with (i:=ILoad S64 (mkAddress RBP (-d)) RSI); [auto| | |].
    - apply decode_stack_load; [|reflexivity]. pose proof (exit_disp _ _ _ Area) as Fit.
      apply fits_signed_iff in Fit. apply fits_signed_iff. lia.
    - intros p n r Touch. cbn [attempted touches ordinary_footprint] in Touch. rewrite Addr in Touch.
      injection Touch as <- <- <-. left. unfold at_slot,stack_slack,s in *. split; [lia|].
      split; [change (stack parent - 8 - d + 8 <= stack (call_machine c) + 8); lia|discriminate].
    - intro tick. cbn [Amd64Step.step]. rewrite Addr.
      pose proof (exit_map _ _ _ Area (at_slot parent d) ltac:(left; unfold at_slot; lia)) as Map.
      change (accessible S64 (at_slot parent d) (tested h v) = true) in Map.
      unfold contents in Thread. change (read_at S64 (bytes (tested h v)) (at_slot parent d) = tls s) in Thread.
      now rewrite Map,Thread. }
  eapply before_report; [exact Load|]. set (t := set_reg S64 RSI (tls s) (tested h v)).
  eapply branch_test with (dst:=dst) (cc:=CondAE) (effect:=binary_flags BCmp S64 (get_reg S64 RDX t) 8);
    [exact Label| |reflexivity|reflexivity|reflexivity|].
  - exists (Basic (Ordinary (IBinary BCmp S64 (SImm 8) RDX))). split; [reflexivity|].
    intros p n r E. rewrite file_attempted_basic in E. discriminate.
  - intro h'. change (get_reg S64 RDX t) with (get_reg S64 RDX v). rewrite Size.
    split; [reflexivity|]. split; [reflexivity|]. now exists h,h'.
Qed.

Lemma read_result v shadow : inline_space c -> backed c v -> get_reg S64 RSI v = tls s ->
  let p := tls s + offset shadow 0 in
  moves a c lo l v [ins "mov" "q" [mem (offset shadow 0) "rsi";reg "rax"]]
    (set_reg S64 RAX (read_at S64 (bytes v) p) v).
Proof.
  intros Space Back Base p.
  destruct (inline_word c v shadow 0 Space Back ltac:(lia)) as (Low & High & Map & _).
  fold s p in Low,High,Map.
  assert (Addr : effective_address (mkAddress RSI (offset shadow 0)) v = p).
  { change (wrap S64 (get_reg S64 RSI v + offset shadow 0) = p). rewrite Base. apply wrap_small. lia. }
  eapply decoded_move with (i:=ILoad S64 (mkAddress RSI (offset shadow 0)) RAX);
    [auto|destruct shadow; reflexivity| |].
  - intros x n need Touch. cbn [attempted touches ordinary_footprint] in Touch.
    rewrite Addr in Touch. injection Touch as <- <- <-. do 5 right. split; [reflexivity|].
    exists 0. split; [lia|]. unfold p,s,offset. destruct shadow; [right|left]; ring.
  - intro h. cbn [Amd64Step.step]. now rewrite Addr,Map.
Qed.

Definition fetch v shadow := set_reg S64 RAX (read_at S64 (bytes v) (tls s + offset shadow 0)) v.

Definition save_data rc parent d v := let t := fetch v false in
  match nm_find d (rc_reg rc) with
  | Some r => set_reg S64 (home_register r) (get_reg (width (temp_is_w rc d)) RAX t) t
  | None => match slot (rc_cx rc) (KTmp d) with
    | Some off => set_bytes (write_at S64 (bytes t) (at_slot parent off) (get_reg S64 RAX t)) t
    | None => t end
  end.

Definition save_lower parent off v := let t := fetch v true in
  set_bytes (write_at S64 (bytes t) (at_slot parent off) (get_reg S64 RAX t)) t.

(** A spill of the address must leave the lower in the buffer intact.
    We need this even when the allocator puts both halves on the stack. *)
Lemma copy_data rc parent d v : inline_space c -> backed c v -> within c parent ->
  get_reg S64 RSI v = tls s -> get_reg S64 RBP v = stack parent - 8 ->
  (nm_find d (rc_reg rc) = None -> exists off, slot (rc_cx rc) (KTmp d) = Some off /\ slot_ok rc parent v off) ->
  let u := save_data rc parent d v in
  moves a c lo l (fetch v false) (rstore_key rc "rax" (KTmp d)) u /\
  mapped u = mapped v /\ get_reg S64 RSI u = tls s /\ get_reg S64 RBP u = stack parent - 8 /\
  read_at S64 (bytes u) (tls s + offset true 0) = read_at S64 (bytes v) (tls s + offset true 0).
Proof.
  intros Space Back Bounds Base BP Spill. unfold save_data,rstore_key.
  destruct (nm_find d (rc_reg rc)) as [r|] eqn:Dest.
  - split.
    + eapply decoded_move with (i:=IMov (width (temp_is_w rc d)) (SReg RAX) (home_register r));
        [auto|destruct (temp_is_w rc d),r; reflexivity|intros; discriminate|].
      intro h. unfold get_reg. rewrite <- zero_upper. reflexivity.
    + destruct r; repeat split; assumption.
  - destruct (Spill eq_refl) as (off & Slot & Good). unfold slot_store,with_slot. rewrite Slot.
    assert (Good' : slot_ok rc parent (fetch v false) off) by (destruct Good; constructor; assumption).
    split; [exact (save_slot a c lo l parent Bounds rc _ off "rax" RAX eq_refl Good' BP)|].
    split; [reflexivity|]. split; [exact Base|]. split; [exact BP|]. rewrite bytes_set_bytes.
    rewrite read_write_at_apart; [reflexivity|].
    destruct (inline_word c v true 0 Space Back ltac:(lia)) as (_ & _ & _ & Apart).
    destruct Bounds as [Hi Limit]. fold s in Hi,Limit,Apart.
    pose proof (slot_limit _ _ _ _ Good) as Floor. pose proof (slot_range _ _ _ _ Good) as Range.
    specialize (Apart (Z.max (at_slot parent off) (tls s + offset true 0))).
    change (tls s + offset true 0 + 8 <= at_slot parent off \/ at_slot parent off + 8 <= tls s + offset true 0).
    unfold at_slot,stack_slack in *. lia.
Qed.

Lemma copy_cell rc parent d v k lower : inline_space c -> backed c v -> within c parent ->
  get_reg S64 RSI v = tls s -> get_reg S64 RBP v = stack parent - 8 ->
  (nm_find d (rc_reg rc) = None -> exists off, slot (rc_cx rc) (KTmp d) = Some off /\ slot_ok rc parent v off) ->
  (forall off, lower = Some off -> slot (rc_cx rc) (KLower (KTmp d)) = Some off /\ slot_ok rc parent v off) ->
  let cell := Cell 0 k (CellValue (Tmp d)) (option_map (fun _ => CellValue (Tmp d)) lower) in
  let u := save_data rc parent d v in
  trace a c lo l (rgeneric_slot_copy rc cell) v (fun t =>
    t = match lower with Some off => save_lower parent off u | None => u end).
Proof.
  intros Space Back Bounds Base BP Spill Lower cell u.
  destruct (copy_data rc parent d v Space Back Bounds Base BP Spill) as (Move & Map & Thread & Frame & _).
  fold u in Move,Map,Thread,Frame. unfold cell. cbn [rgeneric_slot_copy].
  eapply trace_app with (prefix:=[ins "mov" "q" [mem (offset false 0) "rsi";reg "rax"]])
    (mid:=fun t => t = fetch v false).
  { eapply trace_move; [exact (read_result v false Space Back Base)|reflexivity]. }
  intros t ->. eapply trace_app with (mid:=fun t => t = u); [eapply trace_move; [exact Move|reflexivity]|].
  intros t ->. destruct lower as [off|]; [|reflexivity].
  destruct (Lower off eq_refl) as (Slot & Good). cbn [option_map]. unfold slot_store,with_slot. rewrite Slot.
  assert (Back' : backed c u) by (intros x X; rewrite Map; now apply Back).
  assert (Good' : slot_ok rc parent (fetch u true) off).
  { destruct Good. constructor; try assumption. change (accessible S64 (at_slot parent off) u = true).
    unfold accessible. rewrite Map. assumption. }
  eapply trace_app with (prefix:=[ins "mov" "q" [mem (offset true 0) "rsi";reg "rax"]])
    (mid:=fun t => t = fetch u true).
  { eapply trace_move; [exact (read_result u true Space Back' Thread)|reflexivity]. }
  intros t ->. eapply trace_move; [exact (save_slot a c lo l parent Bounds rc _ off "rax" RAX eq_refl Good' Frame)|reflexivity].
Qed.
End Caller.
