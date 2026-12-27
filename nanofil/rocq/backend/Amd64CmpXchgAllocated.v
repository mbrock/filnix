(** The integer [[cas|compare-and-exchange]] needs three values
    in fixed registers. The code first saves the checked address
    in [%rdx]. It can then reuse [%rax] for the expected value
    and [%rcx] for the replacement. Both operands may reside in
    registers or in the frame, or the compiler can supply them as
    constants. Only the result needs a writable home. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory.
From Nanofil Require Semantics.
From Backend Require Import Asm Plan Layout EmitOps EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Total Amd64Frame Amd64Checks Amd64Access Amd64Flow
  Amd64RawLoad Amd64AllocatedHome Amd64AllocatedCheck Amd64AllocatedLoad Amd64AllocatedReload
  Amd64CmpXchg.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Loading the operands

    A 32-bit operand uses the low half of its home. A spill still
    occupies a full slot, so a four-byte read gives the same bits
    as reading the whole slot and narrowing the result. *)

Local Lemma load_low_half rc s n v hs r g :
  sized_register S32 (reg (reg32 r)) = Some g ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  allocated_word rc s n v ->
  run_check hs (rload rc (Tmp n) W r) s = Some (None,set_reg S32 g (wrap S32 v) s).
Proof.
  intros R L E F [l [Loc <-]]. pose proof (home_cases _ _ _ Loc) as H.
  unfold rload, with_slot. cbn [class_half class_suffix reg_name].
  destruct l as [hr|off|]; [| |contradiction].
  - rewrite H.
    assert (D : decode_line (ins "mov" "l" [reg (hreg32 hr); reg (reg32 r)]) =
                Some (IMov S32 (SReg (home_register hr)) g)).
    { change (decode_move S32 (reg (hreg32 hr)) (reg (reg32 r)) =
              Some (IMov S32 (SReg (home_register hr)) g)).
      unfold decode_move. rewrite R. destruct hr; reflexivity. }
    cbn [run_check check_step ins hreg_at]. rewrite D.
    cbn [step source_value read_home]. unfold get_reg. now rewrite wrap_narrower by (cbn; lia).
  - destruct H as [N Slot]. rewrite N, Slot.
    assert (D : decode_line (ins "mov" "l" [mem (-off) "rbp"; reg (reg32 r)]) =
                Some (ILoad S32 (slot_operand off) g)).
    { change (decode_move S32 (mem (-off) "rbp") (reg (reg32 r)) =
              Some (ILoad S32 (slot_operand off) g)).
      unfold decode_move. now rewrite (slot_operand_decodes _ _ _ L E Slot), R. }
    cbn [run_check check_step ins]. rewrite D. cbn [step read_home].
    rewrite (slot_effective_address _ _ _ _ L F Slot), (slot_accessible _ _ _ _ _ L F Slot).
    now rewrite (read_at_narrower S32 S64) by (cbn; lia).
Qed.

(** Reading either integer class places the IR value in the entire
    register, including the zeroes at the top of a 32-bit operand. *)
Lemma allocated_integer_operand rc hs ge live e s k u v val r g :
  class_size k = Some u ->
  sized_register S64 (reg (reg64 r)) = Some g ->
  sized_register S32 (reg (reg32 r)) = Some g ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  allocated_represents rc live e s -> operand_live live v ->
  Semantics.value_x ge e k v = Some (WInt val) ->
  run_check hs (rload rc v k r) s = Some (None,set_reg u g val s).
Proof.
  intros K R64 R32 L E F Rep Live V. destruct v as [n|n|n].
  - destruct (value_x_temporary _ _ _ _ _ _ K V) as [x [Lookup ->]].
    pose proof (Rep n x Live Lookup) as H.
    destruct k; try discriminate K; injection K as <-.
    + rewrite (load_low_half _ _ _ _ _ _ _ R32 L E F H).
      now rewrite wrap_narrower by (cbn; lia).
    + exact (allocated_address_load _ _ _ _ _ _ _ R64 L E F H).
  - rewrite (value_x_constant _ _ _ _ _ _ K V).
    destruct k; try discriminate K; injection K as <-.
    + assert (Fit : immediate_fits S32 (wrap S32 n) = true).
      { unfold immediate_fits. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt.
        pose proof (wrap_range S32 n) as Range. cbn in Range |- *. lia. }
      assert (D : decode_line (ins "mov" "l" [imm (wrap S32 n); reg (reg32 r)]) =
                  Some (IMov S32 (SImm (wrap S32 n)) g)).
      { change (decode_move S32 (imm (wrap S32 n)) (reg (reg32 r)) =
                Some (IMov S32 (SImm (wrap S32 n)) g)).
        unfold decode_move. rewrite R32. unfold sized_source, imm. now rewrite Fit. }
      change (run_check hs [ins "mov" "l" [imm (wrap S32 n); reg (reg32 r)]] s = Some (None, set_reg S32 g (wrap S32 n) s)).
      cbn [run_check check_step ins]. rewrite D. cbn [step source_value]. now rewrite wrap_wrap.
    + exact (allocated_constant_address _ _ _ _ _ _ R64 R32).
  - unfold Semantics.value_x in V. destruct (lookup n (Semantics.ge_globals ge)); discriminate.
Qed.

Definition cas_setup rc k e n :=
  [ins "mov" "q" [reg "rax"; reg "rdx"]] ++ rload rc e k "a" ++ rload rc n k "c".

(** The first input move preserves every home of the second input,
    even when both operands refer to the same temporary. *)
Lemma cas_setup_correct rc hs ge live e s k u expect new ev nv :
  class_size k = Some u ->
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  allocated_represents rc live e s -> operand_live live expect -> operand_live live new ->
  Semantics.value_x ge e k expect = Some (WInt ev) ->
  Semantics.value_x ge e k new = Some (WInt nv) ->
  exists t, run_check hs (cas_setup rc k expect new) s = Some (None,t) /\
    get_reg S64 RDX t = get_reg S64 RAX s /\ get_reg S64 RAX t = ev /\
    get_reg S64 RCX t = nv /\ scratch_only s t /\ bytes t = bytes s.
Proof.
  intros K L E F Rep X Y V N.
  set (p := set_reg S64 RDX (get_reg S64 RAX s) s).
  set (q := set_reg u RAX ev p).
  exists (set_reg u RCX nv q). split.
  - assert (P : scratch_only s p).
    { split; [reflexivity|]. intros. apply regs_set_reg_other. assumption. }
    assert (Q : scratch_only s q).
    { split; [reflexivity|]. intros. unfold q. rewrite regs_set_reg_other by assumption.
      now apply (proj2 P). }
    assert (Fp : frame_placed (rc_cx rc) p)
      by (eapply frame_placed_preserved; [exact F|reflexivity|reflexivity]).
    assert (Fq : frame_placed (rc_cx rc) q)
      by (eapply frame_placed_preserved; [exact F|reflexivity|reflexivity]).
    unfold cas_setup. rewrite run_check_app.
    change (run_check (fun i => hs (S i)) (rload rc expect k "a" ++ rload rc new k "c") p = Some (None,set_reg u RCX nv q)).
    rewrite run_check_app, (allocated_integer_operand rc _ ge live e p k u expect ev "a" RAX
      K eq_refl eq_refl L E Fp (allocated_prefix_preserves _ _ _ _ _ L P eq_refl Rep) X V).
    exact (allocated_integer_operand rc _ ge live e q k u new nv "c" RCX
      K eq_refl eq_refl L E Fq (allocated_prefix_preserves _ _ _ _ _ L Q eq_refl Rep) Y N).
  - pose proof (value_x_range _ _ _ _ _ _ K V) as EV.
    pose proof (value_x_range _ _ _ _ _ _ K N) as NV.
    unfold q, p. repeat split; try reflexivity.
    + rewrite !get_set_reg_other by discriminate. rewrite get_set_reg_same by lia. apply wrap_wrap.
    + rewrite get_set_reg_other by discriminate.
      destruct k; try discriminate K; injection K as <-;
        rewrite ?get_64_set_32, ?get_set_reg_same by lia; now apply wrap_small.
    + destruct k; try discriminate K; injection K as <-;
        rewrite ?get_64_set_32, ?get_set_reg_same by lia; now apply wrap_small.
    + intros. now rewrite !regs_set_reg_other by assumption.
Qed.

(** ## Saving the old value

    A register move into a 32-bit destination keeps the low bits
    and clears the high half. The class of that destination must
    therefore agree with the result width. A spill always stores
    all eight bytes, including any leading zeroes. *)

Lemma save_integer_result rc hs s d l val :
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  key_pm_loc rc (KTmp d) = Some l -> get_reg S64 RAX s = val ->
  (temp_is_w rc d = true -> wrap S32 val = val) ->
  exists t, run_check hs (rstore_key rc "rax" (KTmp d)) s = Some (None,t) /\
    home_written rc s t d l val /\ flags t = flags s /\ mapped t = mapped s /\
    (forall g, outside_register g l -> regs t g = regs s g).
Proof.
  intros L E F D Result Fits. pose proof (home_cases _ _ _ D) as H.
  unfold rstore_key. destruct l as [r|off|]; [| |contradiction].
  - rewrite H. set (z := if temp_is_w rc d then S32 else S64).
    exists (set_reg z (home_register r) (get_reg z RAX s) s). split.
    + unfold z. destruct (temp_is_w rc d), r; reflexivity.
    + split.
      * constructor; try assumption; try reflexivity.
        -- cbn [read_home]. unfold z. destruct (temp_is_w rc d) eqn:Half.
           ++ rewrite get_64_set_32. unfold get_reg. rewrite wrap_wrap.
              rewrite <- (wrap_narrower S32 S64) by (cbn; lia).
              unfold get_reg in Result. rewrite Result. now apply Fits.
           ++ rewrite get_set_reg_same by lia. rewrite <- Result.
              unfold get_reg. apply wrap_wrap.
        -- apply regs_set_reg_other. destruct r; discriminate.
        -- intros x N. apply regs_set_reg_other. intro Eq.
           apply home_register_injective in Eq. congruence.
      * split; [reflexivity|]. split; [reflexivity|]. intros. now apply regs_set_reg_other.
  - destruct H as [Spill Slot]. rewrite Spill, (save_rax _ _ _ _ _ L E Slot F).
    eexists. split; [reflexivity|]. split.
    + constructor; try assumption; try reflexivity.
      * cbn [read_home]. unfold slot_address.
        rewrite bytes_set_bytes, regs_set_bytes, read_write_at_same, <- Result.
        unfold get_reg. apply wrap_wrap.
      * cbn [home_bytes]. now rewrite Result.
    + repeat split.
Qed.

(** The allocator's scratch registers carry the three operands
    to the locked instruction. The byte map in the conclusion
    records the conditional heap write before the result is saved.
    This order also accounts for a spilled destination. *)
Theorem allocated_raw_cas rt hs rc ge live e d l t k z expect new ev nv s :
  let cx := rc_cx rc in
  integer_cas t k = Some z ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_represents rc live e s -> operand_live live expect -> operand_live live new ->
  Semantics.value_x ge e k expect = Some (WInt ev) ->
  Semantics.value_x ge e k new = Some (WInt nv) ->
  key_pm_loc rc (KTmp d) = Some l -> (temp_is_w rc d = true -> k = W) ->
  let a := get_reg S64 RAX s in
  accessible z a s = true ->
  let old := read_at z (bytes s) a in
  let hit := old =? wrap z ev in
  let data := cas_bytes_after z (bytes s) a hit nv in
  exists u, run_flow rt hs (rraw_cas rc t k d expect new) s = Some (None,u,[]) /\
    home_written rc (set_bytes data s) u d l (cas_value t k old) /\
    flags u ZF = hit /\ mapped u = mapped s /\
    (forall g, g <> RAX -> g <> RCX -> g <> RDX -> outside_register g l -> regs u g = regs s g).
Proof.
  intros cx Width L E F Rep X Y V N D Class a Access old hit data.
  destruct (cas_size _ _ _ Width) as [_ [w [K _]]].
  destruct (cas_setup_correct _ hs _ _ _ _ _ _ _ _ _ _ K L E F Rep X Y V N)
    as [p [Setup [Addr [Expected [New [[M G] B]]]]]].
  destruct (cas_operand t) as [[suffix src]|] eqn:Oper;
    [|destruct t as [| |[]]; discriminate].
  set (setup := cas_setup rc k expect new).
  set (body := ins "lock cmpxchg" suffix [reg src; mem 0 "rdx"] :: cas_extension t k).
  assert (Code : rraw_cas rc t k d expect new =
    setup ++ body ++ rstore_key rc "rax" (KTmp d)).
  { unfold setup, body, cas_setup, cas_extension.
    rewrite <- !app_assoc. destruct t as [| |nt]; try discriminate;
      cbn [rraw_cas]; rewrite Oper; reflexivity. }
  assert (Fit : class_size k = Some z -> wrap z ev = ev).
  { intro Z. apply wrap_small. exact (value_x_range _ _ _ _ _ _ Z V). }
  assert (Read : accessible z (get_reg S64 RDX p) p = true).
  { rewrite Addr. unfold accessible. rewrite M. exact Access. }
  destruct (locked_cas_correct rt (advance hs setup) _ _ _ _ _ _ _ _
              Width Oper Expected New Fit Read) as [q [Run [Value [Flag [Data [Map Other]]]]]].
  rewrite Addr, B in Value, Flag, Data. fold a old hit data in Value, Flag, Data.
  assert (Keep : scratch_only s q).
  { split; [now rewrite Map|]. intros. now rewrite Other, G by assumption. }
  assert (Placed : frame_placed cx q).
  { eapply frame_placed_preserved; [exact F| |exact (proj1 Keep)].
    apply (proj2 Keep); discriminate. }
  assert (Half : temp_is_w rc d = true -> wrap S32 (cas_value t k old) = cas_value t k old).
  { intro IsW. apply wrap_small.
    eapply cas_value_range; [exact Width|now rewrite (Class IsW)|apply read_at_range]. }
  destruct (save_integer_result _ (advance (advance hs setup) body) _ _ _ _
              L E Placed D Value Half) as [u [Write [Home [Flags [Mapped Rest]]]]].
  exists u. split.
  - rewrite Code.
    eapply flow_continue with (events := []) (more := []); [exact (checked_flow _ _ _ _ _ Setup)|].
    eapply flow_continue with (events := []) (more := []); [exact Run|now apply checked_flow].
  - split.
    + exact (home_written_after_prefix rc (set_bytes data s) q u _ _ _ Keep Data Home).
    + rewrite Flags, Mapped, (proj1 Keep). split; [exact Flag|]. split; [reflexivity|].
      intros. now rewrite Rest, (proj2 Keep) by assumption.
Qed.
