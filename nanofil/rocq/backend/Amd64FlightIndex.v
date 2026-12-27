(** A byte offset can come from an integer temporary. To add
    two registers, the allocator uses a single indexed [lea].
    Otherwise it loads the pointer into the accumulator and
    adds or subtracts the index from its register or spill.
    The [[check]] will use the sum and the original lower bound. *)

From Stdlib Require Import String ZArith List Bool.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Text Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks Amd64Access Amd64Flow
  Amd64IR Amd64AllocatedHome Amd64AllocatedCheck Amd64FlightAdd.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The index in the IR

    An integer temporary holds the same low bits as its machine
    home. We allow negative indices and arithmetic that wraps.
    A constant uses the same rule for the resulting address. *)

Definition offset_args p v := [FAddress (Tmp p); FValue v].

Definition offset_flight p d v := Flight d Add (offset_args p v) (LowerOf (Tmp p)).

Definition offset_value e v delta :=
  match v with
  | Const z => z = delta
  | Tmp idx => lookup idx e = Some (WInt delta)
  | Global _ => False
  end.

Definition offset_home rc s v delta :=
  match v with
  | Const z => z = delta
  | Tmp idx => allocated_word rc s idx (wrap S64 delta)
  | Global _ => False
  end.

Definition flight_offset rc s e v delta := offset_value e v delta /\ offset_home rc s v delta.

Lemma constant_flight_offset rc s e delta : flight_offset rc s e (Const delta) delta.
Proof. split; reflexivity. Qed.

Lemma live_flight_offset rc s e idx delta live :
  allocated_represents rc live e s -> live idx -> lookup idx e = Some (WInt delta) ->
  flight_offset rc s e (Tmp idx) delta.
Proof. intros Rep Live Value. split; [exact Value|now apply Rep]. Qed.

Lemma offset_step ge cfg b rest j e m p d v delta a c :
  lookup p e = Some (WPtr (mkPtr a c)) -> offset_value e v delta ->
  Semantics.step ge (at_code cfg b (offset_flight p d v :: rest) j e m) =
    Semantics.Next (at_code cfg b rest j (put d (WPtr (mkPtr (raw_address a delta) c)) e) m).
Proof.
  intros P Index. destruct v as [idx|z|]; cbn [offset_value] in Index;
    [|subst z; now apply flight_add_step|contradiction].
  cbn [Semantics.step at_code c_frame c_mem fr_at fr_doomed inst_step offset_flight offset_args
       map_option flight_arg_x value_x flight_cap fr_env].
  rewrite P, Index.
  assert (Sum : wrap S64 (wrap S64 a + wrap S64 delta) = raw_address a delta).
  { rewrite wrap_add_l, wrap_add_r. reflexivity. }
  rewrite <- Sum. reflexivity.
Qed.

(** ## Two register inputs

    The index register cannot be the stack pointer. Both input
    registers belong to the allocator's pool, which also leaves
    the accumulator free for the result. *)

Local Lemma index_lea rt hs s r i :
  let a := get_reg S64 (home_register r) s in
  let delta := get_reg S64 (home_register i) s in
  let loc := mem_index 0 (hreg64 r) (hreg64 i) in
  exists t, run_flow rt hs [ins "lea" "q" [loc; reg "rax"]] s = Some (None,t,[]) /\
    get_reg S64 RAX t = wrap S64 (a + delta) /\ bytes t = bytes s /\ scratch_only s t.
Proof.
  intros a delta loc.
  assert (Addr : indexed_address (LInt 0) (hreg64 r) (hreg64 i) s = Some (wrap S64 (a + delta))).
  { unfold indexed_address.
    assert (M : memory_operand (mem 0 (hreg64 r)) = Some (mkAddress (home_register r) 0))
      by (destruct r; reflexivity).
    assert (I : sized_register S64 (reg (hreg64 i)) = Some (home_register i))
      by (destruct i; reflexivity).
    assert (N : gpr_eqb (home_register i) RSP = false) by (destruct i; reflexivity).
    unfold mem in M. rewrite M, I, N. unfold effective_address.
    cbn [address_base address_displacement]. now rewrite Z.add_0_r, wrap_add_l. }
  exists (set_reg S64 RAX (wrap S64 (a + delta)) s). split.
  - assert (Step : flow_step rt (hs O) (ins "lea" "q" [loc; reg "rax"]) s =
       match indexed_address (LInt 0) (hreg64 r) (hreg64 i) s with
       | Some x => Some (None, set_reg S64 RAX x s, []) | None => None end) by reflexivity.
    rewrite Addr in Step. unfold run_flow. cbn [forward]. now rewrite Step.
  - rewrite get_set_reg_same by reflexivity. split; [apply wrap_wrap|].
    repeat split. intros. now apply regs_set_reg_other.
Qed.

(** ## Reading a spilled operand

    Both addition and subtraction can read an index directly
    from a register or a frame slot. A memory operand needs
    a representable displacement and eight mapped bytes. *)

Local Lemma direct_index (subtract : bool) rt hs rc s idx a delta :
  let cx := rc_cx rc in
  let mnemonic := if subtract then "sub" else "add" in
  let op := if subtract then BSub else BAdd in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  get_reg S64 RAX s = a -> allocated_word rc s idx (wrap S64 delta) ->
  exists arg t, direct_src_operand rc false (Tmp idx) = Some arg /\
    run_flow rt hs [ins mnemonic "q" [arg; reg "rax"]] s = Some (None,t,[]) /\
    get_reg S64 RAX t = raw_address a (if subtract then -delta else delta) /\
    bytes t = bytes s /\ scratch_only s t.
Proof.
  intros cx mnemonic op L E F <- [l [Loc V]].
  set (lhs := get_reg S64 RAX s). set (rhs := wrap S64 delta).
  set (t := set_flags (hs O) (binary_flags op S64 lhs rhs)
    (set_reg S64 RAX (binary_value op S64 lhs rhs) s)).
  assert (Result : get_reg S64 RAX t = raw_address lhs (if subtract then -delta else delta) /\
                   bytes t = bytes s /\ scratch_only s t).
  { unfold t. rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
    split.
    - unfold op, rhs. destruct subtract; cbn [binary_value]; rewrite wrap_wrap.
      + now rewrite wrap_sub_r.
      + now rewrite wrap_add_r.
    - repeat split. intros. now rewrite regs_set_flags, regs_set_reg_other. }
  pose proof (home_cases _ _ _ Loc) as H. cbn [direct_src_operand].
  destruct l as [r|off|]; [| |contradiction].
  - exists (reg (hreg64 r)), t. split; [now rewrite H|]. split; [|exact Result].
    apply checked_flow.
    assert (D : decode_line (ins mnemonic "q" [reg (hreg64 r); reg "rax"]) =
                  Some (IBinary op S64 (SReg (home_register r)) RAX))
      by (unfold mnemonic, op; destruct subtract, r; reflexivity).
    cbn [run_check check_step ins]. rewrite D. unfold t, rhs. rewrite <- V.
    unfold op, mnemonic. destruct subtract; reflexivity.
  - destruct H as [Spill Slot].
    exists (mem (-off) "rbp"), t. split; [now rewrite Spill, Slot|]. split; [|exact Result].
    assert (Step : flow_step rt (hs O) (ins mnemonic "q" [mem (-off) "rbp"; reg "rax"]) s =
      memory_arithmetic op (hs O) (LInt (-off)) "rbp" "rax" s)
      by (unfold op, mnemonic; destruct subtract; reflexivity).
    pose proof (slot_operand_decodes _ _ _ L E Slot) as Dec. unfold mem in Dec.
    unfold memory_arithmetic in Step. rewrite Dec, (slot_effective_address _ _ _ _ L F Slot),
      (slot_accessible _ _ _ S64 _ L F Slot) in Step.
    unfold run_flow. cbn [forward]. rewrite Step. unfold t, rhs. rewrite <- V. reflexivity.
Qed.

Lemma accumulator_move rc p :
  rload_into rc (Tmp p) false "rax" "eax" = rload rc (Tmp p) L "a".
Proof.
  cbn [rload_into rload]. destruct (nm_find p (rc_reg rc)) as [[]|]; reflexivity.
Qed.

Lemma index_with_move (subtract : bool) rt hs rc s p a idx delta :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_word rc s p a -> allocated_word rc s idx (wrap S64 delta) ->
  exists t, run_flow rt hs
      (if subtract then rsub_into rc false (Tmp p) (Tmp idx) None "rax" "eax"
       else ralu_comm_into rc "add" false (Tmp p) (Tmp idx) None "rax" "eax") s =
    Some (None,t,[]) /\ get_reg S64 RAX t = raw_address a (if subtract then -delta else delta) /\
    bytes t = bytes s /\ scratch_only s t.
Proof.
  intros cx L E F Ptr Index. set (u := set_reg S64 RAX a s).
  set (move := rload_into rc (Tmp p) false "rax" "eax").
  assert (Load : run_flow rt hs move s = Some (None,u,[])).
  { unfold move. rewrite accumulator_move. apply checked_flow. now apply allocated_address_load. }
  assert (Kept : allocated_word rc u idx (wrap S64 delta)).
  { refine (allocated_word_preserved rc s u idx _ L eq_refl _ _ Index).
    - intros []; reflexivity.
    - intros. reflexivity. }
  pose proof (frame_placed_preserved _ _ u F eq_refl eq_refl) as Placed.
  assert (A : get_reg S64 RAX u = a).
  { unfold u. rewrite get_set_reg_same by reflexivity.
    apply wrap_small. exact (allocated_word_range _ _ _ _ Ptr). }
  destruct (direct_index subtract rt (advance hs move) rc u idx a delta L E Placed A Kept)
    as [arg [t [Select [Run [Value [B Keep]]]]]].
  exists t. split.
  - destruct subtract; unfold ralu_comm_into, rsub_into; cbn [andb]; rewrite Select;
      exact (flow_continue rt hs move _ s u t [] [] None Load Run).
  - split; [exact Value|]. split; [exact B|]. apply (scratch_trans _ u _); [|exact Keep].
    split; [reflexivity|]. intros. now apply regs_set_reg_other.
Qed.

(** The same proof covers a spilled pointer, a spilled index
    and a pair of spills. Only the two-register case bypasses
    the move to the accumulator. *)
Theorem flight_index_address rt hs rc s p a idx delta :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_word rc s p a -> allocated_word rc s idx (wrap S64 delta) ->
  exists t, run_flow rt hs (rflight_addr_into rc Add (offset_args p (Tmp idx)) None "rax") s =
      Some (None,t,[]) /\
    get_reg S64 RAX t = raw_address a delta /\ bytes t = bytes s /\ scratch_only s t.
Proof.
  intros cx L E F Ptr Index.
  pose proof (index_with_move false rt hs rc s p a idx delta L E F Ptr Index) as Move.
  cbn [rflight_addr_into radd_into offset_args flight_arg_val].
  destruct (nm_find p (rc_reg rc)) as [r|] eqn:R; [|exact Move].
  destruct (nm_find idx (rc_reg rc)) as [i|] eqn:I; [|exact Move].
  assert (Free : forall h, String.eqb (hreg64 h) "rax" = false) by (intros []; reflexivity).
  rewrite !Free.
  destruct Ptr as [l [Loc <-]]. unfold key_pm_loc in Loc. rewrite R in Loc. injection Loc as <-.
  destruct Index as [l [Loc V]]. unfold key_pm_loc in Loc. rewrite I in Loc. injection Loc as <-.
  pose proof (index_lea rt hs s r i) as Run. cbn [read_home] in V |- *.
  cbn zeta in Run. now rewrite V, wrap_add_r in Run.
Qed.

Lemma flight_offset_address rt hs rc s p a v delta :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_word rc s p a -> offset_home rc s v delta ->
  exists t, run_flow rt hs (rflight_addr_into rc Add (offset_args p v) None "rax") s =
      Some (None,t,[]) /\
    get_reg S64 RAX t = raw_address a delta /\ bytes t = bytes s /\ scratch_only s t.
Proof.
  intros cx L E F Ptr Index. destruct v as [idx|z|]; cbn [offset_home] in Index.
  - now apply flight_index_address.
  - subst z. now apply flight_add_address.
  - contradiction.
Qed.
