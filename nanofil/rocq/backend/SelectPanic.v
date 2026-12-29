(** A leaf function may reach a reporter before it links its [[frame]].
    The reporter saves the previous link and the origin in two private
    words, then publishes the frame through the thread's top pointer. *)

From Stdlib Require Import List String ZArith Relations Lia Bool.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditEffect Amd64AuditDecodeProof Amd64File Amd64EmitStack Located SelectRep SelectFile Gimso SelectFragment
  SelectMoves SelectReturn SelectInstall.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition link_ok rc := if rc_framed rc then true else
  match slot (rc_cx rc) KThread with
  | Some d => slot_test rc d && slot_test rc (cx_base (rc_cx rc)) && (16 <=? cx_base (rc_cx rc))
  | None => false end.

Lemma framed_link rc : rc_framed rc = true -> link_ok rc = true.
Proof. unfold link_ok. now intros ->. Qed.

Section Link.
Context {rt code} (a : addresses rt code) (c : function_call) (ge : genv) (lo : layout)
  (post : option target -> lconfig -> machine -> Prop) (l : lconfig).

Lemma before_report {functions : FileCall.table} op suf args pc tail u v : moves a c lo l u [Ins op suf args] v ->
  fragment (FileCall.result functions) a c ge lo post tail (S pc) l v -> fragment (FileCall.result functions) a c ge lo post (Ins op suf args :: tail) pc l u.
Proof.
  intros (o & s & xs & Eq & Safe & Step) More. injection Eq as <- <- <-.
  split; [exact Safe|]. intro h. rewrite Step. exists l. split; [apply rt_refl|]. now left.
Qed.

Lemma link_run {functions : FileCall.table} rc s u pc tail origin : link_ok rc = true -> frame rc s u -> exit_area rc s u ->
  within c s -> tls s = tls (call_machine c) ->
  symbol_address rt (origin_label (cx_name (rc_cx rc)) "c") = Some origin ->
  (forall j v, stack v = stack u -> get_reg S64 RAX v = get_reg S64 RAX u ->
    get_reg S64 RCX v = get_reg S64 RCX u -> mapped v = mapped u -> private_change (call_machine c) u v ->
    fragment (FileCall.result functions) a c ge lo post tail j l v) ->
  fragment (FileCall.result functions) a c ge lo post (rpanic_link rc ++ tail) pc l u.
Proof.
  intros Ok (BP & _ & _ & _ & Words) Area [High Limit] TLS Origin Next.
  unfold rpanic_link,link_ok in *. destruct (rc_framed rc); [apply Next; try reflexivity; intros x _; auto|].
  destruct (slot _ KThread) as [d|] eqn:Slot; [|discriminate].
  set (base := cx_base (rc_cx rc)) in *.
  unfold slot_test in Ok. rewrite !andb_true_iff,!Z.leb_le in Ok.
  pose proof (exit_low _ _ _ Area) as Low. pose proof (exit_limit _ _ _ Area) as Bound.
  pose proof (exit_disp _ _ _ Area) as Fit. apply fits_signed_iff in Fit.
  pose proof (exit_thread _ _ _ Area) as Top. pose proof (get_reg_range S64 RDI s) as Nonneg.
  change (0 <= tls s < size_modulus S64) in Nonneg.
  assert (Ptr : forall v off, get_reg S64 RBP v = stack s - 8 -> 8 <= off <= depth rc ->
    effective_address (mkAddress RBP (-off)) v = at_slot s off).
  { intros v off B R. unfold effective_address. cbn [address_base address_displacement].
    pose proof (get_reg_range S64 RBP v). rewrite B,wrap_small; unfold at_slot in *; lia. }
  assert (Thread : forall v, get_reg S64 RSI v = tls s -> effective_address (mkAddress RSI 16) v = tls s + 16).
  { intros v T. unfold effective_address. cbn [address_base address_displacement]. rewrite T,wrap_small; lia. }
  assert (Access : forall v p, mapped v = mapped u -> (at_slot s (depth rc) <= p <= stack s \/ p = tls s + 16) ->
      accessible S64 p v = true).
  { intros v p Map R. unfold accessible. rewrite Map. exact (exit_map _ _ _ Area p R). }
  assert (Store : forall v off, get_reg S64 RBP v = stack s - 8 -> mapped v = mapped u -> 8 <= off <= depth rc ->
    moves a c lo l v [ins "mov" "q" [reg "rdx"; Layout.mem (-off) "rbp"]]
      (set_bytes (write_at S64 (bytes v) (at_slot s off) (get_reg S64 RDX v)) v)).
  { intros v off B Map R. eapply decoded_move with (i:=IStore S64 RDX (mkAddress RBP (-off))); [auto| | |].
    - apply decode_stack_store; [apply fits_signed_iff; lia|reflexivity].
    - intros p n need Touch. cbn [attempted touches ordinary_footprint] in Touch. rewrite (Ptr v off B R) in Touch.
      injection Touch as <- <- <-. left. change (operand_size S64) with 8. unfold stack_slack. unfold at_slot in *. intuition lia.
    - intro h. cbn [Amd64Step.step]. rewrite (Ptr v off B R), (Access v (at_slot s off) Map ltac:(left; unfold at_slot; lia)). reflexivity. }
  assert (Load : moves a c lo l u [ins "mov" "q" [Layout.mem (-d) "rbp";reg "rsi"]] (set_reg S64 RSI (tls s) u)).
  { eapply decoded_move with (i:=ILoad S64 (mkAddress RBP (-d)) RSI); [auto| | |].
    - apply decode_stack_load; [apply fits_signed_iff; lia|reflexivity].
    - intros p n need Touch. cbn [attempted touches ordinary_footprint] in Touch. rewrite (Ptr u d BP ltac:(lia)) in Touch.
      injection Touch as <- <- <-. left. change (operand_size S64) with 8. unfold stack_slack. unfold at_slot in *. intuition lia.
    - intro h. cbn [Amd64Step.step]. rewrite (Ptr u d BP ltac:(lia)), (Access u (at_slot s d) eq_refl ltac:(left; unfold at_slot; lia)).
      rewrite (Words (at_slot s d) (tls s) ltac:(right; right; left; now exists d)). reflexivity. }
  unfold slot_load,with_slot. rewrite Slot. change thread_top_frame with 16. change eight with 8.
  eapply before_report; [exact Load|]. set (t := set_reg S64 RSI (tls s) u).
  assert (T : get_reg S64 RSI t = tls s) by (unfold t; rewrite get_set_reg_same by reflexivity; now apply wrap_small).
  eapply before_report with (v:=set_reg S64 RDX (top_link s u) t).
  { eapply decoded_move with (i:=ILoad S64 (mkAddress RSI 16) RDX); [auto|reflexivity| |].
    - intros p n need Touch. cbn [attempted touches ordinary_footprint] in Touch. rewrite (Thread t T) in Touch.
      injection Touch as <- <- <-. right; left. change (operand_size S64) with 8. intuition lia.
    - intro h. cbn [Amd64Step.step]. rewrite (Thread t T),(Access t _ eq_refl (or_intror eq_refl)). reflexivity. }
  eapply before_report; [apply Store; [exact BP|reflexivity|lia]|].
  split; [eexists; split; [reflexivity|intros; discriminate]|]. intro h.
  assert (Rip : forall j v, file_step a h j (ins "lea" "q" [rip (origin_label (cx_name (rc_cx rc)) "c");reg "rdx"]) v =
    Some (Go (S j),set_reg S64 RDX origin v)).
  { generalize Origin. generalize (origin_label (cx_name (rc_cx rc)) "c"). intros name Link j v.
    lazy -[symbol_address set_reg]. now rewrite Link. }
  unfold ins in Rip. rewrite Rip. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
  replace (8 - base) with (-(base-8)) by lia. eapply before_report; [apply Store; [exact BP|reflexivity|lia]|].
  assert (Mem : memory_operand (Layout.mem (-base) "rbp") = Some (mkAddress RBP (-base))).
  { assert (Disp : fits_signed S32 (-base) = true) by (apply fits_signed_iff; lia).
    change ((if fits_signed S32 (-base) then Some (mkAddress RBP (-base)) else None) = Some (mkAddress RBP (-base))). now rewrite Disp. }
  split.
  - exists (Basic (Lea (mkAddress RBP (-base)) RDX)). split; [change (option_map Basic (match memory_operand (Layout.mem (-base) "rbp") with
      | Some addr => Some (Lea addr RDX) | None => None end) = Some (Basic (Lea (mkAddress RBP (-base)) RDX))); now rewrite Mem|intros; discriminate].
  - intro h'. assert (Step : forall j v, file_step a h' j (ins "lea" "q" [Layout.mem (-base) "rbp";reg "rdx"]) v =
        Some (Go (S j),set_reg S64 RDX (effective_address (mkAddress RBP (-base)) v) v)).
    { intros j v. assert (Dec : audit_decode (ins "lea" "q" [Layout.mem (-base) "rbp";reg "rdx"]) =
        Some (Lea (mkAddress RBP (-base)) RDX)).
      { change (match memory_operand (Layout.mem (-base) "rbp") with
          | Some addr => Some (Lea addr RDX) | None => None end = Some (Lea (mkAddress RBP (-base)) RDX)). now rewrite Mem. }
      unfold file_step. cbn [ins local_call extra_decode is_ret helper_form]. unfold ins in Dec.
      now rewrite (audit_decode_sound _ _ _ _ _ Dec). }
    unfold ins in Step. rewrite Step. exists l. split; [apply rt_refl|]. left. split; [reflexivity|].
    match goal with |- context [set_reg S64 RDX (effective_address _ _) _] =>
      lazymatch goal with |- ?f ?v => set (out := v) end end.
    eapply before_report with (v:=set_bytes (write_at S64 (bytes out) (tls s + 16) (get_reg S64 RDX out)) out);
      [|apply Next; try reflexivity].
    2: { intros x Away. split; [|reflexivity]. unfold out,t. cbn [bytes set_bytes set_reg].
         pose proof (exit_limit _ _ _ Area). unfold at_slot,stack_slack in *.
         unfold write_at. rewrite !write_bytes_outside by (cbn; lia). reflexivity. }
    eapply decoded_move with (i:=IStore S64 RDX (mkAddress RSI 16)); [auto|reflexivity| |].
    + intros p n need Touch. cbn [attempted touches ordinary_footprint] in Touch. rewrite (Thread out T) in Touch.
      injection Touch as <- <- <-. right; left. change (operand_size S64) with 8. intuition lia.
    + intro havoc. cbn [Amd64Step.step]. rewrite (Thread out T),(Access out _ eq_refl (or_intror eq_refl)). reflexivity.
Qed.
End Link.
