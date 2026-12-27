(** A [[raw-access|raw access]] may use an earlier [[check]].
    The emitter then reloads the certified address and adds the
    byte offset. We recover the exact value that supplied this
    address from the state before the setup ran.

    The stack emitter reloads temporaries from the frame.
    The allocating emitter can use one instruction to add the
    offset to a pointer that already occupies a register. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Syntax Maps Memory.
From Backend Require Import Text Asm Plan Layout EmitInst Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks Amd64Flow
  Amd64Procedure Amd64ProcedureFlow Amd64LoopGuard Amd64LoopAttempt
  Amd64Reload Amd64AllocatedHome Amd64AllocatedReload Amd64Reused.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The value before the setup

    A spilled operand uses the effective address of its frame
    slot. We take the processor's wrapped address here so the
    statement applies even before we know the frame is valid. *)

Inductive reuse_emitter :=
| ReuseAllocated (rc : rctx)
| ReuseStack (cx : ctx).

Definition reuse_context em :=
  match em with ReuseAllocated rc => rc_cx rc | ReuseStack cx => cx end.

Definition reuse_reg em p :=
  match em, p with
  | ReuseAllocated rc, Tmp n => nm_find n (rc_reg rc)
  | _, _ => None
  end.

Definition reuse_slot cx key s :=
  option_map (fun off => read_at S64 (bytes s) (effective_address (slot_operand off) s))
    (slot cx key).

Definition reuse_word rt em p s :=
  match p with
  | Tmp n =>
      match reuse_reg em p with
      | Some r => Some (get_reg S64 (home_register r) s)
      | None => reuse_slot (reuse_context em) (KTmp n) s
      end
  | Const n => Some (wrap S64 n)
  | Global g => option_map (wrap S64) (symbol_address rt (name_text g))
  end.

(** When a frame sits in its intended address range, both ways
    of reading the temporary agree with the corresponding home
    in the representation invariant. *)
Lemma reuse_allocated_word rt rc p s a :
  slots_laid_out (rc_cx rc) -> frame_placed (rc_cx rc) s ->
  allocated_word rc s p a ->
  reuse_word rt (ReuseAllocated rc) (Tmp p) s = Some a.
Proof.
  intros Layout Frame (l & Home & <-). apply home_cases in Home.
  cbn [reuse_word reuse_reg reuse_context].
  destruct l as [r|off|]; [now rewrite Home| |contradiction].
  destruct Home as (Spill & Slot). unfold reuse_slot.
  rewrite Spill, Slot. cbn [option_map read_home].
  now rewrite (slot_effective_address _ _ _ _ Layout Frame Slot).
Qed.

Lemma reuse_stack_word rt cx p s a :
  slots_laid_out cx -> frame_placed cx s -> address_slot cx s p a ->
  reuse_word rt (ReuseStack cx) (Tmp p) s = Some a.
Proof.
  intros Layout Frame (off & Slot & <-).
  cbn [reuse_word reuse_reg reuse_context]. unfold reuse_slot. rewrite Slot.
  cbn [option_map]. now rewrite (slot_effective_address _ _ _ _ Layout Frame Slot).
Qed.

(** ## Single instructions

    A setup instruction has no labels and cannot call a helper.
    We invert its execution to recover the address and show that
    the instruction left memory and its mapping alone. *)

Definition address_move rt (src : machine -> option Z) delta body :=
  Forall instruction_only body /\ Forall shared_line body /\
  forall hs s t, run_flow rt hs body s = Some (None,t,[]) ->
    exists a, src s = Some a /\ get_reg S64 RAX t = raw_address a delta /\
      bytes t = bytes s /\ mapped t = mapped s.

Local Lemma loaded_address s a :
  get_reg S64 RAX (set_reg S64 RAX a s) = raw_address a 0.
Proof.
  rewrite get_set_reg_same by reflexivity.
  unfold raw_address. rewrite Z.add_0_r. reflexivity.
Qed.

Local Lemma frame_move rt cx key :
  address_move rt (reuse_slot cx key) 0 (slot_load cx key "rax").
Proof.
  unfold slot_load, with_slot, reuse_slot.
  destruct (slot cx key) as [off|]; split; [repeat constructor| |repeat constructor|].
  all: split; [constructor; [intros rt' h s; reflexivity|constructor]|].
  all: intros hs s t Run; try discriminate.
  unfold run_flow in Run. cbn [forward] in Run. unfold flow_step in Run.
  cbn [check_step extra_step ins mem reg] in Run.
  change (decode_line _) with (decode_move S64 (mem (-off) "rbp") (reg "rax")) in Run.
  unfold decode_move in Run.
  change (memory_operand (mem _ _)) with
    (if fits_signed S32 (-off) then Some (slot_operand off) else None) in Run.
  destruct (fits_signed S32 (-off)); [|discriminate].
  change (memory_operand (reg "rax")) with (@None address) in Run.
  change (sized_register S64 (reg "rax")) with (Some RAX) in Run.
  cbn [step] in Run. destruct (accessible _ _ _) in Run; [|discriminate].
  injection Run as <-. eexists. split; [reflexivity|]. split.
  - apply loaded_address.
  - now split.
Qed.

Definition reuse_load em p :=
  match em with
  | ReuseAllocated rc => rload rc p L "a"
  | ReuseStack cx => load cx p L "a"
  end.

Local Lemma constant_move rt em n :
  address_move rt (fun _ => Some (wrap S64 n)) 0 (reuse_load em (Const n)).
Proof.
  assert (Shape : Forall instruction_only (reuse_load em (Const n)) /\
                  Forall shared_line (reuse_load em (Const n))).
  { destruct em; cbn [reuse_load rload load class_half].
    all: try unfold load_const_reg.
    all: repeat match goal with
         | |- context [if ?c then _ else _] => destruct c
         end; split; constructor; try constructor; intros; reflexivity. }
  split; [exact (proj1 Shape)|]. split; [exact (proj2 Shape)|].
  intros hs s t Run.
  assert (Value : run_check hs (reuse_load em (Const n)) s =
    Some (None, set_reg S64 RAX (wrap S64 n) s)).
  { destruct em.
    - exact (allocated_constant_address _ _ _ _ "a" RAX eq_refl eq_refl).
    - exact (constant_address _ _ _ _ "a" RAX eq_refl). }
  rewrite (checked_flow _ _ _ _ _ Value) in Run. injection Run as <-.
  exists (wrap S64 n). split; [reflexivity|]. split; [apply loaded_address|now split].
Qed.

Local Lemma global_move rt g :
  address_move rt (fun _ => option_map (wrap S64) (symbol_address rt (name_text g)))
    0 [ins "lea" "q" [rip (name_text g); reg "rax"]].
Proof.
  split; [repeat constructor|]. split; [constructor; [intros rt' h s; reflexivity|constructor]|].
  intros hs s t Run. unfold run_flow in Run. cbn [forward] in Run.
  change (flow_step _ _ _ _) with (symbolic_address rt (name_text g) "rax" s) in Run.
  unfold symbolic_address in Run.
  destruct (symbol_address _ _); [|discriminate]. injection Run as <-.
  eexists. split; [reflexivity|]. split; [|now split].
  rewrite loaded_address. unfold raw_address. rewrite !Z.add_0_r. symmetry. apply wrap_wrap.
Qed.

Lemma reuse_load_move rt em p :
  reuse_reg em p = None ->
  address_move rt (reuse_word rt em p) 0 (reuse_load em p).
Proof.
  destruct p as [n|n|g]; intro Home.
  - destruct em as [rc|cx].
    + cbn [reuse_reg] in Home.
      cbn [reuse_load rload class_half]. rewrite Home.
      unfold reuse_word, reuse_reg. rewrite Home.
      exact (frame_move rt (rc_cx rc) (KTmp n)).
    + exact (frame_move rt cx (KTmp n)).
  - apply constant_move.
  - destruct em; apply global_move.
Qed.

(** The register case includes the displacement in the single
    instruction that computes the operand address. *)
Definition register_setup r delta := [ins "lea" "q" [mem delta (hreg64 r); reg "rax"]].

Lemma register_move rt r delta :
  address_move rt (fun s => Some (get_reg S64 (home_register r) s)) delta
    (register_setup r delta).
Proof.
  split; [repeat constructor|]. split; [constructor; [intros rt' h s; reflexivity|constructor]|].
  intros hs s t Run. unfold run_flow, register_setup in Run. cbn [forward] in Run.
  change (flow_step _ _ _ _) with
    (match memory_operand (mem delta (hreg64 r)) with
     | Some loc => Some (@None string,set_reg S64 RAX (effective_address loc s) s,([] : calls))
     | None => None end) in Run.
  assert (Mem : memory_operand (mem delta (hreg64 r)) =
      if fits_signed S32 delta then Some (mkAddress (home_register r) delta) else None)
    by (destruct r; reflexivity).
  rewrite Mem in Run. destruct (fits_signed S32 delta); [|discriminate]. injection Run as <-.
  eexists. split; [reflexivity|]. split; [|now split].
  rewrite get_set_reg_same by reflexivity. apply wrap_wrap.
Qed.

Lemma offset_move rt delta :
  address_move rt (fun s => Some (get_reg S64 RAX s)) delta (offset_lines delta).
Proof.
  unfold offset_lines. destruct (delta =? 0) eqn:Zero.
  - apply Z.eqb_eq in Zero. subst delta.
    split; [constructor|]. split; [constructor|].
    intros hs s t Run. injection Run as <-. eexists. split; [reflexivity|].
    split; [|now split]. unfold raw_address. rewrite Z.add_0_r.
    now rewrite Z.mod_small by exact (get_reg_range S64 RAX s).
  - split; [repeat constructor|]. split; [constructor; [intros rt' h s; reflexivity|constructor]|].
    intros hs s t Run.
    unfold run_flow in Run. cbn [forward] in Run. unfold flow_step in Run.
    cbn [check_step extra_step ins imm reg] in Run.
    change (decode_line _) with
      (match (if immediate_fits S64 delta then Some (SImm delta) else None) with
       | Some x => Some (IBinary BAdd S64 x RAX) | None => None end) in Run.
    destruct (immediate_fits S64 delta); [|discriminate].
    cbn [step source_value binary_value binary_writes] in Run.
    injection Run as <-. eexists. split; [reflexivity|]. split; [|now split].
    rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
    now rewrite wrap_wrap, wrap_add_r.
Qed.

(** ## Recovering the state before setup

    The later memory instruction can fault. Its arrival alone
    tells us that the setup completed, and each instruction of
    that setup must have run on this visit. *)

Lemma placed_split code pc xs ys :
  placed_at code pc (xs ++ ys) ->
  placed_at code pc xs /\ placed_at code (pc + List.length xs)%nat ys.
Proof.
  intro Body. split.
  - intros i l Line. apply Body. rewrite nth_error_app1; [exact Line|].
    apply nth_error_Some. now rewrite Line.
  - intros i l Line. rewrite <- Nat.add_assoc. apply Body.
    rewrite nth_error_app2 by lia. now rewrite Nat.add_sub_swap, Nat.sub_diag, Nat.add_0_l by lia.
Qed.

Lemma arrival_move rt hs entry code s pc src delta body n v :
  address_move rt src delta body ->
  placed_at code pc body ->
  arrives rt hs entry code s n (pc + List.length body)%nat v ->
  exists k u a, n = (k + List.length body)%nat /\ arrives rt hs entry code s k pc u /\
    src u = Some a /\ get_reg S64 RAX v = raw_address a delta /\
    bytes v = bytes u /\ mapped v = mapped u.
Proof.
  intros (Instructions & Shared & Move) Here Seen.
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Here Instructions Shared Seen)
    as (k & u & Count & At & Run).
  destruct (Move _ _ _ Run) as (a & Source & Address & Memory).
  exists k,u,a. auto.
Qed.

Definition reuse_setup em p delta :=
  match reuse_reg em p with
  | Some r => register_setup r delta
  | None => reuse_load em p ++ offset_lines delta
  end.

Theorem arrival_reuse_setup rt hs entry code s pc em p delta n v :
  let setup := reuse_setup em p delta in
  placed_at code pc setup ->
  arrives rt hs entry code s n (pc + List.length setup)%nat v ->
  exists k u a, n = (k + List.length setup)%nat /\ arrives rt hs entry code s k pc u /\
    reuse_word rt em p u = Some a /\ get_reg S64 RAX v = raw_address a delta /\
    bytes v = bytes u /\ mapped v = mapped u.
Proof.
  unfold reuse_setup. destruct (reuse_reg em p) as [r|] eqn:Home.
  - destruct p as [p|n'|g]; try solve [destruct em; discriminate].
    unfold reuse_word. rewrite Home.
    exact (arrival_move _ _ _ _ _ _ _ _ _ _ _ (register_move rt r delta)).
  - intros Here Seen.
    destruct (placed_split _ _ _ _ Here) as [Load Offset].
    rewrite List.length_app, Nat.add_assoc in Seen.
    destruct (arrival_move _ _ _ _ _ _ _ _ _ _ _ (offset_move rt delta) Offset Seen)
      as (j & t & a' & Later & At & Source & Address & B & M).
    destruct (arrival_move _ _ _ _ _ _ _ _ _ _ _ (reuse_load_move rt em p Home) Load At)
      as (k & u & a & Earlier & Start & Input & Loaded & B' & M').
    injection Source as <-. rewrite Loaded in Address.
    exists k,u,a. split; [rewrite List.length_app; lia|]. split; [exact Start|].
    split; [exact Input|]. split; [|split; congruence].
    rewrite Address. unfold raw_address. rewrite Z.add_0_r.
    now rewrite Z.add_mod_idemp_l by discriminate.
Qed.
