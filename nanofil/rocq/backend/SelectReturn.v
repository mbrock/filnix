(** The last two instructions read the caller's frame pointer and
    return address. The file runner resumes a local caller when the
    popped address belongs to the file. An external call therefore
    needs an explicit promise about its return address. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditEffect Amd64AllocatedHome Amd64StaticUsesLines
  Amd64File Amd64EmitStack Amd64NativeHeap Located LocatedAllocation Gimso SelectHeap SelectFootprint SelectRep SelectFile SelectFragment SelectCopy SelectMoves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition caller_pc s := read_at S64 (bytes s) (stack s).

Lemma pop_address {rt code} (addrs : addresses rt code) h pc u :
  accessible S64 (stack u) u = true ->
  file_step addrs h pc (ins0 "ret" []) u = Some
    (match line_at addrs (caller_pc u) with
     | Some j => Go j
     | None => Halt (Procedure (Returned (caller_pc u))) end,
     set_reg S64 RSP (stack u + 8) u).
Proof.
  intro Read. unfold file_step. cbn [ins0 local_call helper_form is_ret extra_decode].
  rewrite (audit_decode_sound _ _ (Ins "ret" None []) Return _ eq_refl). cbn [audit_step].
  unfold caller_pc, stack in *. rewrite Read. now destruct (line_at addrs _).
Qed.

Section Exit.
Context {rt code} (addrs : addresses rt code) (c : function_call) (ge : genv) (lo : layout)
  (post : option target -> lconfig -> machine -> Prop) (l : lconfig).
Let s := call_machine c.
Hypothesis external : line_at addrs (caller_pc s) = None.
Hypothesis room : limit s <= stack s.

(** The frame pointer selects the saved word regardless of the
    current stack depth. Only the final return advances past the
    caller's return address. *)
Lemma leave_file {result : FileCall.exit_contract} pc u :
  get_reg S64 RBP u = stack s - 8 -> accessible S64 (stack s - 8) u = true ->
  accessible S64 (stack s) u = true -> read_at S64 (bytes u) (stack s - 8) = get_reg S64 RBP s ->
  read_at S64 (bytes u) (stack s) = caller_pc s ->
  let v := set_reg S64 RSP (stack s) (set_reg S64 RBP (get_reg S64 RBP s) u) in
  finished result ge lo c l (Procedure (Returned (caller_pc s))) (set_reg S64 RSP (stack s + 8) v) ->
  fragment result addrs c ge lo post leave_ret pc l u.
Proof.
  intros BP Link RA Saved Word v Done. split.
  - exists (Basic Leave). split; [reflexivity|]. intros p n r Touch.
    rewrite file_attempted_basic in Touch.
    change (Some (wrap S64 (get_reg S64 RBP u + 0),8,Read) = Some (p,n,r)) in Touch.
    rewrite Z.add_0_r in Touch. unfold get_reg in Touch. rewrite wrap_wrap in Touch.
    injection Touch as <- <- <-. left. left. fold (get_reg S64 RBP u). fold s. rewrite BP.
    unfold stack_slack. split; [lia|]. split; [lia|discriminate].
  - intro h. assert (Step : file_step addrs h pc (ins0 "leave" []) u = Some (Go (S pc),v)).
    { unfold file_step. cbn [ins0 local_call helper_form is_ret extra_decode].
      rewrite (audit_decode_sound _ _ (Ins "leave" None []) Leave _ eq_refl). cbn [audit_step]. rewrite BP, Link, Saved.
      replace (stack s - 8 + 8) with (stack s) by lia. reflexivity. }
    rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
    assert (SP : stack v = stack s).
    { unfold v,stack. rewrite get_set_reg_same by easy. apply wrap_wrap. }
    split.
    + exists (Basic Return). split; [reflexivity|]. intros p n r Touch.
      rewrite file_attempted_basic in Touch.
      change (Some (wrap S64 (stack v + 0),8,Read) = Some (p,n,r)) in Touch.
      rewrite SP, Z.add_0_r in Touch. unfold stack,get_reg in Touch. rewrite wrap_wrap in Touch.
      injection Touch as <- <- <-. left. left. fold (get_reg S64 RSP s). fold (stack s). fold s.
      unfold stack_slack. split; [lia|]. split; [lia|discriminate].
    + intro h'. rewrite pop_address by (rewrite SP; exact RA).
      assert (Back : caller_pc v = caller_pc s) by (unfold caller_pc at 1; rewrite SP; exact Word).
      now rewrite Back, external, SP.
Qed.
End Exit.

(** ## Returning a scalar

    The result travels in RDX. The caller reads the low byte of RAX
    to distinguish success from an exception, so the callee clears
    EAX before it restores the caller's registers. *)
Section Scalar.
Context {rt code} (addrs : addresses rt code) (c : function_call) (lo : layout) (l : lconfig).
Let s := call_machine c.

Lemma return_load rc u e src x (half : bool) name r :
  (name = "d" /\ r = RDX \/ name = "c" /\ r = RCX \/ name = "a" /\ r = RAX) ->
  input_word half rc s u e src x -> get_reg S64 RBP u = stack s - 8 ->
  moves addrs c lo l u (rload rc src (if half then W else L) name)
    (set_reg S64 r (wrap (width half) x) u).
Proof.
  intros Dest Input BP. unfold rload. replace (class_half (if half then W else L)) with (Some half)
    by (destruct half; reflexivity).
  assert (Full : spells (reg64 name) r) by (destruct Dest as [[-> ->]|[[-> ->]|[-> ->]]]; reflexivity).
  assert (Low : register (reg32 name) = Some (S32,r)) by (destruct Dest as [[-> ->]|[[-> ->]|[-> ->]]]; reflexivity).
  destruct src as [n|v|]; [|unfold input_word in Input; subst x; now apply constant|contradiction].
  destruct Input as [_ Loc]. destruct (nm_find n (rc_reg rc)) as [a|].
  - subst x. eapply decoded_move with (i:=IMov (width half) (SReg (home_register a)) r);
      [auto|destruct Dest as [[-> ->]|[[-> ->]|[-> ->]]],a,half; reflexivity|intros; discriminate|].
    intro h. unfold get_reg. rewrite wrap_narrower by (destruct half; cbn; lia).
    rewrite <- zero_upper. reflexivity.
  - destruct Loc as (off & At & Slot & ->). unfold with_slot. rewrite At.
    exact (reload addrs c lo l (call_machine c) (conj (Z.le_refl _) eq_refl) rc u off half _ _ r Slot BP Full Low).
Qed.

Definition cleared h u := set_flags h (binary_flags BXor S32 (get_reg S32 RAX u) (get_reg S32 RAX u))
  (set_reg S32 RAX 0 u).

Lemma success_flag {result : FileCall.exit_contract} ge post pc u tail :
  (forall h, fragment result addrs c ge lo post tail (S pc) l (cleared h u)) ->
  fragment result addrs c ge lo post (ins "xor" "l" [reg "eax"; reg "eax"] :: tail) pc l u.
Proof.
  intro Rest. split.
  - exists (Basic (Ordinary (IBinary BXor S32 (SReg RAX) RAX))). split; [reflexivity|].
    intros p n need Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. assert (Run : file_step addrs h pc (ins "xor" "l" [reg "eax";reg "eax"]) u = Some (Go (S pc),cleared h u)).
    { unfold cleared. rewrite <- (Z.lxor_nilpotent (get_reg S32 RAX u)) at 1. reflexivity. }
    rewrite Run. exists l. split; [apply rt_refl|]. left. split; [reflexivity|apply Rest].
Qed.
End Scalar.

(** ## Restoring the saved registers

    A saved slot lies inside the mapped frame. Unlike a spill slot,
    it holds a word that the callee must restore, so it cannot pass
    the test that allows a spill to overwrite that word. *)
Record exit_area rc s u : Prop := {
  exit_nonneg : 0 <= depth rc;
  exit_low : depth rc + 24 <= stack s;
  exit_limit : limit s <= at_slot s (depth rc);
  exit_thread : tls s + 24 <= size_modulus S64;
  exit_apart : tls s + 24 <= at_slot s (depth rc) \/ stack s + 8 <= tls s;
  exit_disp : fits_signed S32 (depth rc) = true;
  exit_map : forall p, (at_slot s (depth rc) <= p /\ p <= stack s \/ p = tls s + 16) -> accessible S64 p u = true;
  exit_saves : forall r d, In (r,d) (rc_saves rc) -> 8 <= d <= depth rc;
  exit_link : rc_framed rc = true -> 8 <= cx_base (rc_cx rc) <= depth rc /\
    exists d, slot (rc_cx rc) KThread = Some d /\ 8 <= d <= depth rc
}.

(** Reporter arguments leave RSP alone. Once the frame fits, the
    reporter can call the runtime from anywhere in the function. *)
Lemma frame_stack c rc s u : within c s -> frame rc s u -> exit_area rc s u ->
  limit (call_machine c) <= stack u <= stack (call_machine c).
Proof.
  intros [High Limit] [_ [SP _]] Area. pose proof (exit_limit _ _ _ Area).
  pose proof (exit_nonneg _ _ _ Area). unfold at_slot in *. lia.
Qed.

(** After the callee removes its frame, the caller must still see the
    heap and result words that the callee left behind. The proof for
    the whole file uses these facts to finish the return. *)
Definition reports functions (result : FileCall.exit_contract)
    ge lo c last u K ro o lw := let s := call_machine c in forall v,
  lfinal ge lo last o -> SelectTerms.same_exit (Returned (caller_pc s)) o -> mapped v = mapped u ->
  (forall p, p < tls s+16 \/ tls s+24 <= p -> bytes v p = bytes u p) ->
  FileCall.result functions c (Returned (caller_pc s)) v o (lc_mem last) ->
  FileCall.returned_words K ro (lc_mem last) c (caller_pc s) v o ->
  (match FileCall.returned_pointer o with Some _ => get_reg S64 RCX v = lw | _ => True end) ->
  result c (Returned (caller_pc s)) v o (lc_mem last).

Lemma read_saved_at {rt code} (a : addresses rt code) c lo l rc s u : within c s -> exit_area rc s u ->
  forall v d name r x, 8 <= d <= depth rc -> spells name r ->
  get_reg S64 RBP v = stack s - 8 -> mapped v = mapped u -> contents s v d = x ->
  moves a c lo l v [ins "mov" "q" [Layout.mem (-d) "rbp";reg name]] (set_reg S64 r x v).
Proof.
  intros [Upper Same] Area v d name r x Range Name BP Map Cell. destruct Area as [_ Low Limit _ _ Fit Back _ _].
  assert (Addr : effective_address (mkAddress RBP (-d)) v = at_slot s d).
  { unfold effective_address. cbn [address_base address_displacement]. pose proof (get_reg_range S64 RBP v).
    rewrite BP,wrap_small; unfold at_slot in *; lia. }
  eapply decoded_move with (i:=ILoad S64 (mkAddress RBP (-d)) r); [auto| | |].
  - apply decode_stack_load; [|exact Name]. apply fits_signed_iff in Fit. apply fits_signed_iff. lia.
  - intros p n need Touch. cbn [attempted touches ordinary_footprint] in Touch. rewrite Addr in Touch.
    injection Touch as <- <- <-. left. change (operand_size S64) with 8. unfold at_slot in *.
    unfold stack_slack. split; [lia|]. split; [lia|discriminate].
  - intro h. cbn [Amd64Step.step]. rewrite Addr. unfold accessible. rewrite Map.
    specialize (Back (at_slot s d) ltac:(left; unfold at_slot; lia)). unfold accessible in Back. rewrite Back.
    unfold contents in Cell. now rewrite Cell.
Qed.

Section Restore.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout)
  (post : option target -> lconfig -> machine -> Prop) (l : lconfig) (rc : rctx) (u : machine).
Let s := call_machine c.
Hypothesis Area : exit_area rc s u.

Lemma read_saved v d name r x : 8 <= d <= depth rc -> spells name r ->
  get_reg S64 RBP v = stack s - 8 -> mapped v = mapped u -> contents s v d = x ->
  moves a c lo l v [ins "mov" "q" [Layout.mem (-d) "rbp";reg name]] (set_reg S64 r x v).
Proof. exact (read_saved_at a c lo l rc s u (conj (Z.le_refl _) eq_refl) Area v d name r x). Qed.

Lemma restore_list {result : FileCall.exit_contract} waiting pc v : incl waiting (rc_saves rc) -> get_reg S64 RBP v = stack s - 8 ->
  mapped v = mapped u ->
  (forall r d, In (r,d) waiting -> contents s v d = get_reg S64 (home_register r) s) ->
  (forall r, In r callee_saved_hregs -> (forall d, ~ In (r,d) waiting) ->
    get_reg S64 (home_register r) v = get_reg S64 (home_register r) s) ->
  (forall j t, mapped t = mapped v -> bytes t = bytes v -> get_reg S64 RBP t = stack s - 8 ->
    get_reg S64 RAX t = get_reg S64 RAX v -> get_reg S64 RDX t = get_reg S64 RDX v ->
    get_reg S64 RCX t = get_reg S64 RCX v -> xmm_bits t = xmm_bits v ->
    (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) t = get_reg S64 (home_register r) s) ->
    fragment result a c ge lo post leave_ret j l t) ->
  fragment result a c ge lo post (callee_save_restores waiting ++ leave_ret) pc l v.
Proof.
  revert pc v. induction waiting as [|[r d] tail IH]; intros pc v Sub BP Map Values Regs End.
  - apply End; auto.
  - destruct (read_saved v d (hreg64 r) (home_register r) _
      (exit_saves _ _ _ Area _ _ (Sub _ (or_introl eq_refl))) (home_spelling r) BP Map (Values r d (or_introl eq_refl)))
      as (op & suf & args & Eq & Safe & Step). injection Eq as <- <- <-.
    split; [exact Safe|]. intro h. rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
    apply IH; [intros z Z; apply Sub; now right|destruct r; exact BP|exact Map| | |].
    + intros q off InQ. apply Values. now right.
    + intros q Q Miss. destruct (hreg_eqb q r) eqn:E.
      * assert (q = r) by (destruct q,r; discriminate || reflexivity). subst q.
        rewrite get_set_reg_same by easy. unfold get_reg. apply wrap_wrap.
      * rewrite get_set_reg_other by (destruct q,r; discriminate). apply Regs; [exact Q|].
        intros off [Eq|InQ]; [injection Eq as <-; destruct r; discriminate|now elim (Miss off)].
    + intros j t M B P A D C X Rest. apply End; try assumption; destruct r; assumption.
Qed.
(** The link points at the previous frame after the store. Neither
    the saved registers nor either half of a pointer result can lie
    in the eight bytes that the store replaces. *)
Lemma unlink {result : FileCall.exit_contract} pc tail : frame rc s u ->
  (forall j v, mapped v = mapped u ->
    (forall p, p < tls s + 16 \/ tls s + 24 <= p -> bytes v p = bytes u p) ->
    top_link s v = top_link s s -> get_reg S64 RBP v = stack s - 8 ->
    get_reg S64 RDX v = get_reg S64 RDX u -> get_reg S64 RCX v = get_reg S64 RCX u ->
    xmm_bits v = xmm_bits u ->
    (forall r, get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
    fragment result a c ge lo post tail j l v) ->
  fragment result a c ge lo post (rframe_pop rc ++ tail) pc l u.
Proof.
  intros (BP & _ & _ & _ & Words) Continue. unfold rframe_pop. destruct (rc_framed rc) eqn:F.
  2: { apply Continue; auto. apply Words. right; right; right; right; right. now rewrite F. }
  destruct (exit_link _ _ _ Area F) as (Base & d & Slot & Range).
  assert (Thread : contents s u d = tls s).
  { apply Words. right; right; left. now exists d. }
  set (base := cx_base (rc_cx rc)).
  assert (Prev : contents s u base = top_link s s).
  { apply Words. right; right; right; right; right. rewrite F. now left. }
  set (t := set_reg S64 RSI (tls s) u).
  set (v := set_reg S64 RDI (top_link s s) t).
  set (p := tls s + 16).
  set (out := set_bytes (write_at S64 (bytes v) p (top_link s s)) v).
  destruct (read_saved u d "rsi" RSI _ Range eq_refl BP eq_refl Thread) as (op & suf & args & E & Safe & Step).
  injection E as <- <- <-.
  destruct (read_saved t base "rdi" RDI _ Base eq_refl BP eq_refl Prev) as (op & suf & args & E & Safe' & Step').
  injection E as <- <- <-.
  assert (Addr : effective_address (mkAddress RSI 16) v = p).
  { unfold effective_address. cbn [address_base address_displacement].
    change (wrap S64 (wrap S64 (wrap S64 (tls s)) + 16) = p). unfold p,tls,get_reg. rewrite !wrap_wrap.
    fold (get_reg S64 RDI s).
    apply wrap_small. pose proof (get_reg_range S64 RDI s). pose proof (exit_thread _ _ _ Area). unfold tls in *. lia. }
  assert (Store : moves a c lo l v [ins "mov" "q" [reg "rdi"; Layout.mem 16 "rsi"]] out).
  { eapply decoded_move with (i:=IStore S64 RDI (mkAddress RSI 16)); [auto|reflexivity| |].
    - intros q n need Touch. cbn [attempted touches ordinary_footprint] in Touch. rewrite Addr in Touch.
      injection Touch as <- <- <-. right; left. fold s. change (operand_size S64) with 8. unfold p. intuition lia.
    - intro h. cbn [Amd64Step.step]. rewrite Addr.
      assert (M : accessible S64 p v = true) by exact (exit_map _ _ _ Area p (or_intror eq_refl)).
      assert (Value : get_reg S64 RDI v = top_link s s).
      { unfold v. rewrite get_set_reg_same by easy. apply wrap_small,read_at_range. }
      now rewrite M,Value. }
  destruct Store as (op & suf & args & E & Safe'' & Step''). injection E as <- <- <-.
  unfold frame_pop,slot_load,with_slot. rewrite Slot. fold base. change thread_top_frame with 16.
  split; [exact Safe|]. intro h. rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  split; [exact Safe'|]. intro h'. rewrite Step'. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  split; [exact Safe''|]. intro h''. rewrite Step''. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  apply Continue; try reflexivity; [| |exact BP|intros r; destruct r; reflexivity].
  - intros q Apart. apply write_bytes_outside. unfold p. cbn. lia.
  - unfold top_link,out,p. cbn [bytes set_bytes]. rewrite read_write_at_same. apply wrap_small,read_at_range.
Qed.

(** The return sequence leaves the two result registers alone. The
    caller sees the old frame link even when the callee published a
    frame for the collector. *)
Lemma unwind {result : FileCall.exit_contract} pc : frame rc s u ->
  (forall k t, mapped t = mapped u ->
    (forall p, p < tls s + 16 \/ tls s + 24 <= p -> bytes t p = bytes u p) ->
    top_link s t = top_link s s -> get_reg S64 RBP t = stack s - 8 ->
    accessible S64 (stack s - 8) t = true -> accessible S64 (stack s) t = true ->
    read_at S64 (bytes t) (stack s - 8) = get_reg S64 RBP s ->
    read_at S64 (bytes t) (stack s) = caller_pc s -> get_reg S64 RAX t = 0 ->
    get_reg S64 RDX t = get_reg S64 RDX u -> get_reg S64 RCX t = get_reg S64 RCX u ->
    xmm_bits t = xmm_bits u ->
    (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) t = get_reg S64 (home_register r) s) ->
    fragment result a c ge lo post leave_ret k l t) ->
  fragment result a c ge lo post (rframe_pop rc ++ rsuccess rc Plan.Registers) pc l u.
Proof.
  intros Frame End. apply unlink; [exact Frame|].
  intros j v Map Same Top BP D C Lanes Registers. destruct Frame as (_ & _ & _ & Rest & Words).
  pose proof (exit_nonneg _ _ _ Area). pose proof (exit_limit _ _ _ Area).
  assert (Keep : forall p, at_slot s (depth rc) <= p <= stack s ->
    read_at S64 (bytes v) p = read_at S64 (bytes u) p).
  { intros p Range. apply read_at_agree. intros i I. cbn in I. apply Same. pose proof (exit_apart _ _ _ Area). lia. }
  apply success_flag. intro h. apply restore_list; [apply incl_refl|exact BP|exact Map| | |].
  - intros r d InD. pose proof (exit_saves _ _ _ Area _ _ InD). unfold contents.
    cbn [cleared set_flags set_reg bytes]. rewrite Keep by (unfold at_slot; lia).
    apply Words. right; right; right; left. now exists r,d.
  - intros r CS Miss. rewrite <- (Rest r CS Miss), <- Registers. destruct r; reflexivity.
  - intros k t M B P A X Y Lanes' Saved. change (bytes t = bytes v) in B. change (mapped t = mapped v) in M.
    assert (Back : forall p, at_slot s (depth rc) <= p <= stack s -> accessible S64 p t = true).
    { intros p R. unfold accessible. rewrite M,Map. apply (exit_map _ _ _ Area p (or_introl R)). }
    apply End; [congruence|now rewrite B|unfold top_link; now rewrite B|exact P|apply Back; unfold at_slot; lia|
      apply Back; unfold at_slot; lia| | |exact A|now rewrite <- D|now rewrite <- C|exact (eq_trans Lanes' Lanes)|exact Saved].
    + rewrite B,Keep by (unfold at_slot; lia). apply Words. right; left; auto.
    + rewrite B,Keep by (unfold at_slot; lia). apply Words. left; auto.
Qed.

Lemma packet_epilogue {functions : FileCall.table} {result} pc last o K ro arrays : returns_outside a c -> frame rc s u ->
  lreachable ge lo l last -> lfinal ge lo last o ->
  private_heap s K (lc_mem last) ro arrays u ->
  SelectTerms.same_exit (Returned (caller_pc s)) o ->
  (forall v, mapped v = mapped u -> (forall p, p < tls s+16 \/ tls s+24 <= p -> bytes v p = bytes u p) ->
    get_reg S64 RAX v = 0 ->
    get_reg S64 RDX v = get_reg S64 RDX u -> get_reg S64 RCX v = get_reg S64 RCX u ->
    xmm_bits v = xmm_bits u -> FileCall.returned_words K ro (lc_mem last) c (caller_pc s) v o) ->
  (match FileCall.returned_pointer o with Some p => match ptr_cap p with
    | Fn n => functions n = Some (get_reg S64 RCX u)
    | OpaqueFn b => get_reg S64 RCX u = b
    | Special _ i => get_reg S64 RCX u = addr i
    | _ => True end
   | _ => True end) ->
  reports functions result ge lo c last u K ro o (get_reg S64 RCX u) ->
  fragment result a c ge lo post (rframe_pop rc ++ rsuccess rc Plan.Registers) pc l u.
Proof.
  intros External Frame Path Final Heap Exit Result Pin Report. apply unwind; [exact Frame|].
  intros k t Map Same Top BP Link RA Old Word A X Y Lanes Saved.
  pose proof (exit_nonneg _ _ _ Area). pose proof (exit_limit _ _ _ Area).
  apply leave_file; [exact External|fold s; unfold at_slot in *; lia|exact BP|exact Link|exact RA|exact Old|exact Word|].
  exists last,o. split; [exact Path|]. split; [exact Final|].
  split; [exact Exit|]. apply Report; [exact Final|exact Exit|exact Map|exact Same| | |].
  3: { destruct (FileCall.returned_pointer o); [exact Y|exact I]. }
  2: { apply Result; [exact Map|exact Same|exact A|exact X|exact Y|exact Lanes]. }
  split.
      * exists K,ro,arrays. split.
        -- apply Heap; [exact Map|]. intros p Outside. split; [apply Same; lia|exact (f_equal (fun f => f p) Map)].
        -- apply Result; [exact Map|exact Same|exact A|exact X|exact Y|exact Lanes].
      * split; [reflexivity|]. split; [unfold stack at 1; now rewrite get_set_reg_same by easy|].
        split; [change (wrap S64 (wrap S64 (get_reg S64 RBP s)) = get_reg S64 RBP s); unfold get_reg; now rewrite !wrap_wrap|].
        split; [intros r CS; specialize (Saved r CS); destruct r; exact Saved|].
        split; [exact Top|]. destruct (FileCall.returned_pointer o); [|exact I].
        repeat rewrite get_set_reg_other by discriminate. rewrite Y. exact Pin.
Qed.
(** A register result does not depend on any bytes inside the thread record. *)
Lemma epilogue {functions : FileCall.table} {result} pc last o K ro arrays : returns_outside a c -> frame rc s u ->
  lreachable ge lo l last -> lfinal ge lo last o ->
  private_heap s K (lc_mem last) ro arrays u ->
  SelectTerms.same_exit (Returned (caller_pc s)) o ->
  (forall v, private_change s u v -> get_reg S64 RAX v = 0 ->
    get_reg S64 RDX v = get_reg S64 RDX u -> get_reg S64 RCX v = get_reg S64 RCX u ->
    xmm_bits v = xmm_bits u -> FileCall.registers K ro (lc_mem last) (fn_ret (call_function c)) (caller_pc s) v o) ->
  (match FileCall.returned_pointer o with Some p => match ptr_cap p with
    | Fn n => functions n = Some (get_reg S64 RCX u)
    | OpaqueFn b => get_reg S64 RCX u = b
    | Special _ i => get_reg S64 RCX u = addr i
    | _ => True end
   | _ => True end) ->
  reports functions result ge lo c last u K ro o (get_reg S64 RCX u) ->
  fragment result a c ge lo post (rframe_pop rc ++ rsuccess rc Plan.Registers) pc l u.
Proof.
  intros External Frame Path Final Heap Exit Result Pin Report.
  refine (packet_epilogue pc last o K ro arrays External Frame Path Final Heap Exit _ Pin Report).
  intros v Map Same A X Y Lanes. apply register_words. apply Result; try assumption.
  intros p Outside. split; [apply Same; lia|now rewrite Map].
Qed.
End Restore.

(** ## Returning a pointer

    A pointer result uses RDX for the address and RCX for the
    [[lower]]. The address can come from a register or a spill.
    The lower always comes from a slot unless the pointer is a literal. *)
Definition pair_input rc s u src x lw := match src with
  | Const z => x = z /\ lw = 0
  | Global _ => False
  | Tmp n =>
      (match nm_find n (rc_reg rc) with
       | Some r => x = get_reg S64 (home_register r) u
       | None => exists d, slot (rc_cx rc) (KTmp n) = Some d /\ 8 <= d <= depth rc /\ x = contents s u d
       end) /\ exists d, slot (rc_cx rc) (KLower (KTmp n)) = Some d /\ 8 <= d <= depth rc /\ lw = contents s u d
  end.

Lemma pair_loads {rt code} (a : addresses rt code) c lo rc u l src x lw :
  let s := call_machine c in let v := set_reg S64 RDX (wrap S64 x) u in
  exit_area rc s u -> get_reg S64 RBP u = stack s - 8 -> pair_input rc s u src x lw ->
  moves a c lo l u (rload rc src L "d") v /\
  moves a c lo l v (rlower_load rc src "rcx") (set_reg S64 RCX lw v).
Proof.
  intros s v Area BP Input. destruct src as [n|z|]; [| |contradiction].
  - destruct Input as [Address (d & Slot & Range & Lower)]. split.
    + cbn [rload class_half]. destruct (nm_find _ _) as [r|].
      * unfold v. rewrite Address. eapply decoded_move with (i:=IMov S64 (SReg (home_register r)) RDX);
          [auto|destruct r; reflexivity|intros; discriminate|].
        intro h. unfold get_reg. now rewrite wrap_wrap.
      * destruct Address as (off & Home & Extent & Addr). unfold with_slot,v. rewrite Home,Addr.
        rewrite wrap_small by apply read_at_range.
        exact (read_saved a c lo l rc u Area u off "rdx" RDX _ Extent eq_refl BP eq_refl eq_refl).
    + unfold rlower_load,lower_load,slot_load,with_slot. rewrite Slot.
      exact (read_saved a c lo l rc u Area v d "rcx" RCX lw Range eq_refl BP eq_refl (eq_sym Lower)).
  - destruct Input as [-> ->]. split.
    + exact (constant a c lo l u z false "rdx" "edx" RDX eq_refl eq_refl).
    + eapply decoded_move with (i:=IMov S64 (SImm 0) RCX); [auto|reflexivity|intros; discriminate|reflexivity].
Qed.

(** The caller needs both the address and the [[lower]] of a returned
    pointer. The callee loads both words before it discards its frame. *)
Lemma pair_exit {functions : FileCall.table} {result} md c {rt code} (a : addresses rt code) ge lo rc f st locals b m fuel u src x lw cap prefix K ro arrays :
  let s := call_machine c in let pm := lo_place lo f in
  let first := at_inst f st locals [] b prefix (JRet src) m fuel in
  let last := at_inst f st locals [] b [] (JRet src) m fuel in
  (exists m', invalidate_locals locals m = Some m') ->
  exit_area rc s u -> frame rc s u -> call_function c = f -> fn_ret f = RClass P ->
  pair_input rc s u src x lw -> value_x ge (view pm st) P src = Some (WPtr (mkPtr (wrap S64 x) cap)) ->
  lreachable ge lo first last ->
  returns_outside a c -> private_heap s K m ro arrays u ->
  (forall v, private_change s u v -> lower_on K m ro v lw cap) ->
  (match cap with Fn n => functions n = Some lw | OpaqueFn b => lw = b
    | Special _ i => lw = addr i | _ => True end) ->
  reports functions result ge lo c last u K ro (Ret (WPtr (mkPtr (wrap S64 x) cap))) lw ->
  implements result md c a ge lo (rejump_lines rc b None (EJumpPlain (PReturnValue (RClass P) src Plan.Registers)))
    first u (fun _ _ => False).
Proof.
  intros s pm first last [after Free] Area Frame Entry RetType Input Value Path External Heap Root Pin Report _ _ post.
  assert (Wide : wrap S64 lw = lw).
  { destruct src; [|destruct Input as [_ ->]; reflexivity|contradiction].
    destruct Input as [_ (off & _ & _ & ->)]. apply wrap_small,read_at_range. }
  destruct (pair_loads a c lo rc u first src x lw Area (proj1 Frame) Input)
    as [(op & suf & args & Load & Safe & Step) (op' & suf' & args' & Lower & Safe' & Step')].
  cbn [rejump_lines rpjump_lines rret_value]. rewrite Load,Lower. intros pc Here.
  split; [exact Safe|]. intro h. rewrite Step. exists first. split; [apply rt_refl|]. left. split; [reflexivity|].
  split; [exact Safe'|]. intro h'. rewrite Step'. exists last. split; [exact Path|]. left. split; [reflexivity|].
  refine (epilogue (functions:=functions) a c ge lo post last rc (set_reg S64 RCX lw (set_reg S64 RDX (wrap S64 x) u)) _ _ last (Ret (WPtr (mkPtr (wrap S64 x) cap))) K ro arrays
    External _ (rt_refl _ _ _) _ Heap I _ _ _).
  - destruct Area. constructor; assumption.
  - destruct Frame as (BP & SP & TP & Regs & Words).
    split; [exact BP|]. split; [exact SP|]. split; [exact TP|]. split; [|exact Words].
    intros r CS Miss. specialize (Regs r CS Miss). destruct r; exact Regs.
  - exists st. split; [apply loses_same|].
    change (Semantics.step ge (mkConfig (Semantics.mkFrame f (view pm st) locals None (Exec b [] (JRet src))) [] m fuel) =
      Done (Ret (WPtr (mkPtr (wrap S64 x) cap)))). cbn -[value_x view invalidate_locals]. rewrite RetType.
    cbn -[value_x view invalidate_locals]. rewrite Value. unfold return_step. cbn -[invalidate_locals]. now rewrite Free.
  - intros v Change A X Y _. rewrite Entry,RetType. cbn [FileCall.registers exit_registers]. split; [exact A|]. rewrite X,Y.
    rewrite get_set_reg_other by discriminate. rewrite !get_set_reg_same by easy.
    rewrite Wide,wrap_wrap. split; [reflexivity|now apply Root].
  - cbn [ptr_cap]. rewrite get_set_reg_same by easy. now rewrite Wide.
  - rewrite get_set_reg_same by easy. rewrite Wide. exact Report.
Qed.

(** A void return has no move into RDX. The instruction that clears
    the exception flag can also step past erased source locations. *)
Theorem void_return {functions : FileCall.table} {result} md c {rt code} (addrs : addresses rt code) ge lo rc f st locals b m fuel u prefix :
  let s := call_machine c in let sy := Abi.module_symbols md in
  (exists m', invalidate_locals locals m = Some m') ->
  (exists pl, Abi.lower_function sy f = Some pl /\ allocated_context sy f pl = Some rc) ->
  exit_area rc s u -> fn_ret (call_function c) = RVoid -> returns_outside addrs c ->
  lreachable ge lo (at_inst f st locals [] b prefix JRetVoid m fuel) (at_inst f st locals [] b [] JRetVoid m fuel) ->
  (exists K ro arrays, private_heap s K m ro arrays u /\
    reports functions result ge lo c (at_inst f st locals [] b [] JRetVoid m fuel) u K ro RetVoid (get_reg S64 RCX u)) ->
  implements result md c addrs ge lo (rejump_lines rc b None (EJumpPlain (PReturnVoid Plan.Registers)))
    (at_inst f st locals [] b prefix JRetVoid m fuel) u (fun _ _ => False).
Proof.
  intros s sy [after Free] (pl & Plan & Ctx) Area Signature External Path (K & ro & arrays & Heap & Report) _ (_ & p & r & P & R & State) post.
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some r) in R. rewrite Ctx in R. injection R as <-.
  destruct State as [Homes Frame].
  unfold rejump_lines,rpjump_lines. destruct (rframe_pop rc ++ rsuccess rc Plan.Registers) eqn:E.
  { apply app_eq_nil in E as [_ Bad]. discriminate. }
  intros pc Here. rewrite <- E.
  refine (epilogue addrs c ge lo post _ rc u Area pc _ RetVoid K ro arrays External Frame Path _ Heap I _ I Report).
  - exists st. split; [apply loses_same|]. unfold final,Semantics.step,jump_step,return_step. cbn -[invalidate_locals]. now rewrite Free.
  - intros v _ A _ _ _. rewrite Signature. exact A.
Qed.

Theorem scalar_return {functions : FileCall.table} {result} md c {rt code} (addrs : addresses rt code) ge lo rc f st locals b m fuel u src x (half : bool) prefix :
  let s := call_machine c in let k := if half then W else L in
  let sy := Abi.module_symbols md in let pm := lo_place lo f in
  (exists m', invalidate_locals locals m = Some m') ->
  (exists pl, Abi.lower_function sy f = Some pl /\ allocated_context sy f pl = Some rc) ->
  exit_area rc s u -> call_function c = f -> fn_ret f = RClass k -> returns_outside addrs c ->
  input_word half rc s u (view pm st) src x ->
  lreachable ge lo (at_inst f st locals [] b prefix (JRet src) m fuel) (at_inst f st locals [] b [] (JRet src) m fuel) ->
  (exists K ro arrays, private_heap s K m ro arrays u /\
    reports functions result ge lo c (at_inst f st locals [] b [] (JRet src) m fuel) u K ro (Ret (WInt (wrap (width half) x))) (get_reg S64 RCX u)) ->
  implements result md c addrs ge lo (rejump_lines rc b None (EJumpPlain (PReturnValue (RClass k) src Plan.Registers)))
    (at_inst f st locals [] b prefix (JRet src) m fuel) u (fun _ _ => False).
Proof.
  intros s k sy pm [after Free] (pl & Plan & Ctx) Area Entry RetType External Input Path (K & ro & arrays & Heap & Report).
  set (l := at_inst f st locals [] b [] (JRet src) m fuel).
  set (y := wrap (width half) x).
  assert (Final : lfinal ge lo l (Ret (WInt y))).
  { exists st. split; [apply loses_same|].
    change (Semantics.step ge (mkConfig (Semantics.mkFrame f (view pm st) locals None (Exec b [] (JRet src))) [] m fuel) =
      Done (Ret (WInt y))). cbn -[value_x view invalidate_locals]. rewrite RetType. unfold k. cbn -[value_x view invalidate_locals].
    rewrite (input_value _ _ _ ge _ _ _ half Input). unfold return_step. cbn -[invalidate_locals]. now rewrite Free. }
  intros _ (_ & pl' & rc' & Plan' & Ctx' & State) post.
  change (Abi.lower_function sy f = Some pl') in Plan'. rewrite Plan in Plan'. injection Plan' as <-.
  change (allocated_context sy f pl = Some rc') in Ctx'. rewrite Ctx in Ctx'. injection Ctx' as <-.
  destruct State as [Homes (BP & SP & TP & Rest & Words)].
  change (get_reg S64 RBP u = stack s - 8) in BP.
  assert (Lines : rejump_lines rc b None (EJumpPlain (PReturnValue (RClass k) src Plan.Registers)) =
    rload rc src k "d" ++ rframe_pop rc ++ rsuccess rc Plan.Registers).
  { unfold k. destruct half; reflexivity. }
  rewrite Lines. destruct (return_load addrs c lo (at_inst f st locals [] b prefix (JRet src) m fuel) rc u _ src x half "d" RDX
    (or_introl (conj eq_refl eq_refl)) Input BP)
    as (op & suf & args & Load & Safe & Step).
  unfold k. rewrite Load. intros pc Here. split; [exact Safe|]. intro h. rewrite Step.
  exists l. split; [exact Path|]. left. split; [reflexivity|].
  refine (epilogue addrs c ge lo post l rc (set_reg S64 RDX y u) _ _ l _ K ro arrays External _ (rt_refl _ _ _) Final Heap I _ I Report).
  - destruct Area. constructor; assumption.
  - split; [exact BP|]. split; [exact SP|]. split; [exact TP|]. split; [|exact Words].
    intros r CS Miss. specialize (Rest r CS Miss). destruct r; exact Rest.
  - intros v _ A X _ _. rewrite Entry,RetType. unfold k. destruct half; split; try exact A;
      rewrite X; change (wrap S64 (wrap S64 y) = y); rewrite wrap_wrap; apply wrap_wider; cbn; lia.
Qed.
