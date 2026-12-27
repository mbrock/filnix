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

(** ## Choosing the destination

    A fused address or a spill goes through the accumulator.
    A separate flight can put the address in a register that
    will survive the next call. The same instructions work for
    both destinations, except that a move can disappear when
    the operand already occupies the destination register. *)

Definition add_register (dst : option hreg) :=
  match dst with Some r => home_register r | None => RAX end.

Definition add_name (dst : option hreg) :=
  match dst with Some r => hreg64 r | None => "rax" end.

Definition add_result dst s t a :=
  get_reg S64 (add_register dst) t = a /\ bytes t = bytes s /\ mapped t = mapped s /\
  forall g, g <> add_register dst -> g <> RCX -> regs t g = regs s g.

Local Lemma target_alias dst r :
  String.eqb (hreg64 r) (add_name dst) = true -> home_register r = add_register dst.
Proof. destruct dst as [[]|], r; discriminate || reflexivity. Qed.

Local Lemma register_value rc s p a r :
  allocated_word rc s p a -> nm_find p (rc_reg rc) = Some r ->
  get_reg S64 (home_register r) s = a.
Proof.
  intros [l [Loc <-]] Home. unfold key_pm_loc in Loc. rewrite Home in Loc.
  now injection Loc as <-.
Qed.

Local Lemma move_address hs rc s p a dst name32 :
  slots_laid_out (rc_cx rc) -> frame_encodable (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  allocated_word rc s p a ->
  exists u, run_check hs (rload_into rc (Tmp p) false (add_name dst) name32) s =
    Some (None,u) /\ add_result dst s u a.
Proof.
  intros L E F Ptr.
  assert (R : sized_register S64 (reg (reg64 (add_name dst))) = Some (add_register dst))
    by (destruct dst as [[]|]; reflexivity).
  pose proof (allocated_address_load _ _ _ _ hs _ _ R L E F Ptr) as Load.
  assert (Name : reg64 (add_name dst) = add_name dst) by (destruct dst as [[]|]; reflexivity).
  unfold rload in Load. cbn [class_half reg_name] in Load. rewrite Name in Load.
  assert (Move : add_result dst s (set_reg S64 (add_register dst) a s) a).
  { unfold add_result. rewrite get_set_reg_same by reflexivity.
    rewrite wrap_small by exact (allocated_word_range _ _ _ _ Ptr).
    repeat split. intros. now apply regs_set_reg_other. }
  cbn [rload_into].
  destruct (nm_find p (rc_reg rc)) as [r|] eqn:Home.
  - destruct (String.eqb (hreg64 r) (add_name dst)) eqn:Same.
    + exists s. split; [reflexivity|]. split.
      * rewrite <- (target_alias dst r Same). exact (register_value _ _ _ _ _ Ptr Home).
      * repeat split; reflexivity.
    + eexists. exact (conj Load Move).
  - eexists. exact (conj Load Move).
Qed.

(** ## Adding the offset

    The processor can read a signed immediate from the add
    instruction itself. For a wider offset the emitter first
    puts the entire word in the count register. *)

Local Lemma add_after_moves rt hs s t a delta lines arg src dst :
  run_check hs lines s = Some (None,t) ->
  add_result dst s t a -> source_value S64 src t = wrap S64 delta ->
  decode_line (ins "add" "q" [arg; reg (add_name dst)]) =
    Some (IBinary BAdd S64 src (add_register dst)) ->
  exists u, run_flow rt hs (lines ++ [ins "add" "q" [arg; reg (add_name dst)]]) s =
      Some (None,u,[]) /\ add_result dst s u (raw_address a delta).
Proof.
  intros Load [<- [B [M G]]] V Decode. eexists. split.
  - apply checked_flow. rewrite run_check_app, Load. cbn [run_check check_step ins].
    rewrite Decode. reflexivity.
  - unfold add_result. cbn [step binary_value binary_writes].
    rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
    rewrite V, wrap_wrap, wrap_add_r. split; [reflexivity|]. split; [exact B|].
    split; [exact M|]. intros. now rewrite regs_set_flags, regs_set_reg_other, G.
Qed.

Local Lemma add_immediate delta iv dst :
  integer_immediate false delta = Some iv ->
  fits_signed S32 iv = true /\
  decode_line (ins "add" "q" [imm iv; reg (add_name dst)]) =
    Some (IBinary BAdd S64 (SImm iv) (add_register dst)).
Proof.
  intro Select.
  assert (Fits : fits_signed S32 iv = true).
  { unfold integer_immediate in Select.
    destruct ((_ <=? _) && (_ <=? _)) eqn:Bound; [|discriminate].
    apply fits_signed_iff. change (- two31 <= iv < two31).
    injection Select as <-. rewrite andb_true_iff, !Z.leb_le in Bound. lia. }
  split; [exact Fits|].
  assert (D : decode_line (ins "add" "q" [imm iv; reg (add_name dst)]) =
    match (if fits_signed S32 iv then Some (SImm iv) else None) with
    | Some x => Some (IBinary BAdd S64 x (add_register dst)) | None => None end)
    by (destruct dst as [[]|]; reflexivity).
  now rewrite D, Fits.
Qed.

(** A different destination register lets the emitter use an
    effective address instruction instead of a move and an add. *)
Local Lemma add_lea rt hs s src iv dst :
  fits_signed S32 iv = true ->
  let a := get_reg S64 (home_register src) s in
  exists t, run_flow rt hs [ins "lea" "q" [mem iv (hreg64 src); reg (add_name dst)]] s =
    Some (None,t,[]) /\ add_result dst s t (raw_address a iv).
Proof.
  intros Fit a.
  assert (Mem : memory_operand (mem iv (hreg64 src)) =
                Some (mkAddress (home_register src) iv)).
  { unfold memory_operand, mem. destruct src; rewrite Fit; reflexivity. }
  assert (Step : flow_step rt (hs O)
            (ins "lea" "q" [mem iv (hreg64 src); reg (add_name dst)]) s =
          match memory_operand (mem iv (hreg64 src)) with
          | Some loc => Some (None,set_reg S64 (add_register dst) (effective_address loc s) s,[])
          | None => None end) by (destruct dst as [[]|]; reflexivity).
  rewrite Mem in Step. eexists. split.
  - unfold run_flow. cbn [forward]. rewrite Step. reflexivity.
  - unfold add_result. rewrite get_set_reg_same by reflexivity. split.
    + apply wrap_wrap.
    + repeat split. intros. now apply regs_set_reg_other.
Qed.

Theorem flight_address_into rt hs rc s p a delta dst :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_word rc s p a ->
  exists t, run_flow rt hs
      (rflight_addr_into rc Add (flight_add_args p delta) dst (add_name dst)) s =
    Some (None,t,[]) /\ add_result dst s t (raw_address a delta).
Proof.
  intros cx L E F Ptr.
  set (name32 := match dst with Some r => hreg32 r | None => "eax" end).
  set (move := rload_into rc (Tmp p) false (add_name dst) name32).
  destruct (move_address hs rc s p a dst name32 L E F Ptr) as [u [Load Ready]].
  fold move in Load.
  assert (Add : ralu_comm_into rc "add" false (Tmp p) (Const delta)
                  dst (add_name dst) name32 =
          move ++ match integer_immediate false delta with
                  | Some iv => [ins "add" "q" [imm iv; reg (add_name dst)]]
                  | None => rload rc (Const delta) Syntax.L "c" ++
                            [ins "add" "q" [reg "rcx"; reg (add_name dst)]]
                  end).
  { unfold move. unfold ralu_comm_into. destruct dst; cbn [val_uses_hreg andb direct_src_operand];
      destruct (integer_immediate false delta); reflexivity. }
  cbn [rflight_addr_into flight_add_args flight_arg_val radd_into]. fold name32 move. rewrite Add.
  destruct (integer_immediate false delta) as [iv|] eqn:Select.
  - destruct (add_immediate _ _ dst Select) as [Fit Decode].
    pose proof (RegsProof.imm32_congruent _ _ _ Select) as V.
    destruct (nm_find p (rc_reg rc)) as [r|] eqn:Home.
    + pose proof (register_value _ _ _ _ _ Ptr Home) as Value.
      assert (Addr : raw_address a iv = raw_address a delta)
        by exact (RegsProof.imm32_add_mod_sound false a _ _ Select).
      destruct (iv =? 0) eqn:Zero.
      * apply Z.eqb_eq in Zero. subst iv. exists u. split; [now apply checked_flow|].
        rewrite <- Addr.
        unfold raw_address. rewrite Z.add_0_r, Z.mod_small; [exact Ready|].
        exact (allocated_word_range _ _ _ _ Ptr).
      * destruct (String.eqb (hreg64 r) (add_name dst)) eqn:Same.
        -- rewrite (target_alias dst r Same) in Value.
           exact (add_after_moves rt hs s s a delta [] (imm iv) (SImm iv) dst eq_refl
                    (conj Value (conj eq_refl (conj eq_refl (fun _ _ _ => eq_refl)))) V Decode).
        -- rewrite <- Addr, <- Value.
           now apply add_lea.
    + exact (add_after_moves rt hs s u a delta move (imm iv) (SImm iv) dst Load Ready V Decode).
  - set (lines := move ++ rload rc (Const delta) Syntax.L "c" ++
                    [ins "add" "q" [reg "rcx"; reg (add_name dst)]]).
    replace (match nm_find p (rc_reg rc) with Some _ => lines | None => lines end)
      with lines by (destruct (nm_find p (rc_reg rc)); reflexivity).
    unfold lines.
    rewrite app_assoc.
    set (v := set_reg S64 RCX (wrap S64 delta) u).
    refine (add_after_moves rt hs s v a delta _ (reg "rcx") (SReg RCX) dst _ _ _ _).
    + rewrite run_check_app, Load. apply allocated_constant_address; reflexivity.
    + destruct Ready as [Value [B [M G]]]. split.
      * unfold v. rewrite get_set_reg_other; [exact Value|destruct dst as [[]|]; discriminate].
      * split; [exact B|]. split; [exact M|]. intros. unfold v.
        now rewrite regs_set_reg_other, G.
    + unfold v. cbn [source_value]. rewrite get_set_reg_same by reflexivity. apply wrap_wrap.
    + destruct dst as [[]|]; reflexivity.
Qed.

(** The fused case keeps every allocated register intact. *)
Theorem flight_add_address rt hs rc s p a delta :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_word rc s p a ->
  exists t, run_flow rt hs (rflight_addr_into rc Add (flight_add_args p delta) None "rax") s =
      Some (None,t,[]) /\
    get_reg S64 RAX t = raw_address a delta /\ bytes t = bytes s /\ scratch_only s t.
Proof.
  intros cx L E F Ptr.
  destruct (flight_address_into rt hs rc s p a delta None L E F Ptr)
    as [t [Run [V [B [M G]]]]].
  exists t. split; [exact Run|]. split; [exact V|]. split; [exact B|].
  split; [exact M|]. intros. now apply G.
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
