(** A [[flight]] can add a constant to the address of a pointer
    and carry its [[capability]] forward. When the result feeds
    only a checked access, the allocator can leave it in the
    scratch registers. We follow the instructions that compute
    both words, including additions that wrap. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require RegsProof.
From Backend Require Import Text Asm Plan Layout EmitInst Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks Amd64Flight Amd64Access
  Amd64Fused Amd64Flow Amd64PointerCheck Amd64IR Amd64AllocatedHome Amd64AllocatedCheck
  Amd64AllocatedReload Amd64AllocatedReused.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The address in the IR

    The IR projects the address and reads the offset as a long
    integer. Both conversions reduce modulo the word size. We
    can postpone that reduction until after the addition. *)

Definition flight_add_args p delta := [FAddress (Tmp p); FValue (Const delta)].

Definition flight_add p d delta :=
  Flight d Add (flight_add_args p delta) (LowerOf (Tmp p)).

Lemma flight_add_step ge cfg b rest j e m p d delta a c :
  lookup p e = Some (WPtr (mkPtr a c)) ->
  Semantics.step ge (at_code cfg b (flight_add p d delta :: rest) j e m) =
    Semantics.Next (at_code cfg b rest j (put d (WPtr (mkPtr (raw_address a delta) c)) e) m).
Proof.
  intro P.
  cbn [Semantics.step at_code c_frame c_mem fr_at fr_doomed inst_step flight_add flight_add_args
       map_option flight_arg_x value_x flight_cap fr_env].
  rewrite P.
  assert (Sum : wrap S64 (wrap S64 a + wrap S64 delta) = raw_address a delta).
  { rewrite wrap_add_l, wrap_add_r. reflexivity. }
  rewrite <- Sum. reflexivity.
Qed.

Lemma flight_add_exact a delta :
  raw_address (raw_address a delta) 0 = raw_address a delta.
Proof. unfold raw_address. rewrite Z.add_0_r. apply Z.mod_mod. discriminate. Qed.

(** ## Adding the offset

    A spilled address needs a move before the addition. If the
    constant does not fit the signed immediate, the code loads it
    into a second register. Both sequences end with an addition
    to the accumulator. *)

Local Lemma load_into_rax rc p :
  rload_into rc (Tmp p) false "rax" "eax" = rload rc (Tmp p) L "a".
Proof.
  unfold rload_into, rload. cbn [class_half].
  destruct (nm_find p (rc_reg rc)) as [[]|]; reflexivity.
Qed.

Local Lemma add_after_moves rt hs s t a delta lines arg src :
  run_check hs lines s = Some (None,t) ->
  bytes t = bytes s -> scratch_only s t ->
  get_reg S64 RAX t = a -> source_value S64 src t = wrap S64 delta ->
  decode_line (ins "add" "q" [arg; reg "rax"]) = Some (IBinary BAdd S64 src RAX) ->
  exists u, run_flow rt hs (lines ++ [ins "add" "q" [arg; reg "rax"]]) s =
      Some (None,u,[]) /\
    get_reg S64 RAX u = raw_address a delta /\ bytes u = bytes s /\ scratch_only s u.
Proof.
  intros Load Bytes Keep <- V Decode. eexists. split.
  - apply checked_flow. rewrite run_check_app, Load. cbn [run_check check_step ins].
    rewrite Decode. reflexivity.
  - cbn [step binary_value binary_writes].
    rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
    rewrite V, wrap_wrap, wrap_add_r. split; [reflexivity|]. split; [exact Bytes|].
    eapply scratch_after; [exact Keep|reflexivity|]. intros.
    now rewrite regs_set_flags, regs_set_reg_other.
Qed.

Local Lemma add_immediate delta iv :
  integer_immediate false delta = Some iv ->
  -2147483648 <= iv <= 2147483647 /\
  decode_line (ins "add" "q" [imm iv; reg "rax"]) = Some (IBinary BAdd S64 (SImm iv) RAX).
Proof.
  intro Select.
  assert (Range : -2147483648 <= iv <= 2147483647).
  { unfold integer_immediate in Select.
    destruct ((_ <=? _) && (_ <=? _)) eqn:Bound; [|discriminate].
    injection Select as <-. rewrite andb_true_iff, !Z.leb_le in Bound. exact Bound. }
  split; [exact Range|].
  change (match (if fits_signed S32 iv then Some (SImm iv) else None) with
          | Some x => Some (IBinary BAdd S64 x RAX) | None => None end =
          Some (IBinary BAdd S64 (SImm iv) RAX)).
  assert (Fits : fits_signed S32 iv = true).
  { rewrite fits_signed_iff. change (-2147483648 <= iv < 2147483648). lia. }
  now rewrite Fits.
Qed.

(** The allocator can add a nonzero immediate to a register
    address with one effective address instruction. It can copy
    the register directly when the immediate is zero. *)
Theorem flight_add_address rt hs rc s p a delta :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_word rc s p a ->
  exists t, run_flow rt hs (rflight_addr_into rc Add (flight_add_args p delta) None "rax") s =
      Some (None,t,[]) /\
    get_reg S64 RAX t = raw_address a delta /\ bytes t = bytes s /\ scratch_only s t.
Proof.
  intros cx L E F Ptr.
  set (u := set_reg S64 RAX a s).
  assert (A : get_reg S64 RAX u = a).
  { unfold u. rewrite get_set_reg_same by reflexivity.
    apply wrap_small. exact (allocated_word_range _ _ _ _ Ptr). }
  assert (S : scratch_only s u).
  { split; [reflexivity|]. intros. now apply regs_set_reg_other. }
  pose proof (allocated_address_load rc s p a hs "a" RAX eq_refl L E F Ptr) as Load.
  fold u in Load.
  cbn [rflight_addr_into flight_add_args flight_arg_val radd_into].
  destruct (integer_immediate false delta) as [iv|] eqn:Select.
  - destruct (add_immediate _ _ Select) as [Range Decode].
    destruct (nm_find p (rc_reg rc)) as [r|] eqn:Home.
    + assert (Addr : raw_address a iv = raw_address a delta).
      { exact (RegsProof.imm32_add_mod_sound false a _ _ Select). }
      rewrite <- Addr. destruct (iv =? 0) eqn:Zero.
      * apply Z.eqb_eq in Zero. subst iv. rewrite load_into_rax.
        exists u. split; [now apply checked_flow|].
        split; [|exact (conj eq_refl S)]. rewrite A. unfold raw_address.
        rewrite Z.add_0_r. symmetry. apply Z.mod_small. exact (allocated_word_range _ _ _ _ Ptr).
      * assert (Other : String.eqb (hreg64 r) "rax" = false) by (destruct r; reflexivity).
        rewrite Other.
        destruct (allocated_reused_address rt hs rc s p a 0 false iv L E F Ptr Range)
          as [t [Run [V [_ Post]]]].
        unfold allocated_reused_prefix in Run. rewrite Home in Run.
        exists t. exact (conj Run (conj V Post)).
    + unfold ralu_comm_into; cbn [andb direct_src_operand]. rewrite load_into_rax, Select.
      exact (add_after_moves rt hs s u a delta _ (imm iv) (SImm iv) Load eq_refl S A
        (RegsProof.imm32_congruent _ _ _ Select) Decode).
  - set (code := ralu_comm_into rc "add" false (Tmp p) (Const delta) None "rax" "eax").
    replace (match nm_find p (rc_reg rc) with Some _ => code | None => code end)
      with code by (destruct (nm_find p (rc_reg rc)); reflexivity).
    unfold code, ralu_comm_into. cbn [andb direct_src_operand].
    rewrite load_into_rax, Select. cbn [option_map]. rewrite app_assoc.
    set (v := set_reg S64 RCX (wrap S64 delta) u).
    refine (add_after_moves rt hs s v a delta _ (reg "rcx") (SReg RCX) _ eq_refl _ _ _ eq_refl).
    + rewrite run_check_app, Load. apply allocated_constant_address; reflexivity.
    + split; [reflexivity|]. intros. unfold v, u. now rewrite !regs_set_reg_other.
    + unfold v. rewrite get_set_reg_other by discriminate. exact A.
    + unfold v. cbn [source_value]. rewrite get_set_reg_same by reflexivity. apply wrap_wrap.
Qed.

(** ## The lower bound

    The addition leaves the frame and the heap intact. We can
    therefore reload the original root and use the same header
    and object bytes when we check the new address. *)

Lemma scratch_trans s u t :
  scratch_only s u -> scratch_only u t -> scratch_only s t.
Proof.
  intros [M G] [N H]. split; [now rewrite N|].
  intros. now rewrite H, G by assumption.
Qed.

Lemma heap_operand_kept cx s t m a n base c side :
  scratch_only s t -> bytes t = bytes s ->
  heap_operand cx s m a n base c side -> heap_operand cx t m a n base c side.
Proof.
  intros [Map G] B Obj. destruct Obj as [|base r ro side H R Payload Prior].
  - constructor.
  - econstructor; [|exact R| |exact Prior].
    + eapply header_reloaded; [exact B|exact Map| |exact H].
      exact (lower_reg _ _ _ _ H).
    + unfold payload. rewrite B, Map, (G RBP) by discriminate. exact Payload.
Qed.

Definition flight_check rc p n rights al :=
  rlower_load rc (Tmp p) "rcx" ++ access_check (rc_cx rc) (mkKind n (rights_write rights) al).

Lemma flight_checked_span rc hs s t m p a base c n rights al :
  let cx := rc_cx rc in
  supported_check n al -> slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  (exists root, slot cx (KLower (KTmp p)) = Some root /\
    read_at S64 (bytes s) (slot_address root s) = base) ->
  heap_operand cx s m a n base c None ->
  scratch_only s t -> bytes t = bytes s -> get_reg S64 RAX t = a ->
  span_run cx t m (flight_check rc p n rights al) a base c n rights al hs.
Proof.
  intros cx N L E F [root [Slot Base]] Obj Keep B A.
  assert (BP : regs t RBP = regs s RBP) by (apply (proj2 Keep); discriminate).
  pose proof (frame_placed_preserved _ _ _ F BP (proj1 Keep)) as Placed.
  refine (checked_span_after_load cx t m (rlower_load rc (Tmp p) "rcx") a base c None
    n rights al hs N (heap_operand_kept _ _ _ _ _ _ _ _ _ Keep B Obj) _).
  exists (set_reg S64 RCX base t). split.
  - apply allocated_lower_load; [reflexivity|exact L|exact E|exact Placed|].
    exists root. split; [exact Slot|]. unfold slot_address. now rewrite B, BP.
  - split; [now rewrite get_set_reg_other by discriminate|]. split.
    + rewrite get_set_reg_same by reflexivity. rewrite <- Base. apply wrap_small, read_at_range.
    + split; [reflexivity|]. split; [reflexivity|]. intros. now apply regs_set_reg_other.
Qed.

Lemma avoids_flight_check dst rc p n rights al :
  supported_check n al -> avoids dst (flight_check rc p n rights al) = true.
Proof.
  intros [_ Align]. unfold flight_check, avoids. rewrite forallb_app.
  apply andb_true_iff. split.
  - apply avoids_slot_load.
  - destruct Align as [-> | [-> | [-> | ->]]], rights; reflexivity.
Qed.
