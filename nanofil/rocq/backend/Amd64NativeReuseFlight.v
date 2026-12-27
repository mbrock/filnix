(** A pointer load under an earlier [[check]] needs both words
    of its input. The first move retrieves the address. The
    second retrieves the [[lower]] word from a root. Only the
    address changes when the emitter adds the displacement. *)

From Stdlib Require Import String List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Memory.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Frame Amd64Checks Amd64Flow Amd64Procedure
  Amd64ProcedureFlow Amd64LoopGuard Amd64LoopOperand Amd64LoopAttempt
  Amd64TraceDeterminism Amd64AtomicAttempt Amd64StackAtomic Amd64AllocatedHome
  Amd64Reused Amd64NativeReuseSetup.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The two words in the frame

    The stack and register emitters both keep roots in frame
    slots. A constant has a zero lower word. The emitter has no
    instruction for loading a global's lower word directly. *)

Definition reuse_root cx p s :=
  match p with
  | Tmp n => reuse_slot cx (KLower (KTmp n)) s
  | Const _ => Some 0
  | Global _ => None
  end.

Lemma reuse_root_slot cx p s root :
  slots_laid_out cx -> frame_placed cx s ->
  slot cx (KLower (KTmp p)) = Some root ->
  reuse_root cx (Tmp p) s = Some (read_at S64 (bytes s) (slot_address root s)).
Proof.
  intros Layout Frame Slot.
  unfold reuse_root, reuse_slot. rewrite Slot. cbn [option_map].
  now rewrite (slot_effective_address _ _ _ _ Layout Frame Slot).
Qed.

Lemma root_frame cx p s t :
  bytes t = bytes s -> get_reg S64 RBP t = get_reg S64 RBP s ->
  reuse_root cx p t = reuse_root cx p s.
Proof.
  intros Bytes Frame. destruct p; try reflexivity.
  unfold reuse_root, reuse_slot, slot_operand, effective_address.
  cbn [address_base address_displacement]. now rewrite Bytes, Frame.
Qed.

(** Here a pointer in a register uses an ordinary move. The
    emitter needs the unadjusted address until it has loaded
    both words. *)
Lemma reuse_reload rt em p :
  address_move rt (reuse_word rt em p) 0 (reuse_load em p).
Proof.
  destruct (reuse_reg em p) as [r|] eqn:Home; [|now apply reuse_load_move].
  destruct em as [rc|cx], p as [n|n|g]; try discriminate Home.
  cbn [reuse_reg] in Home. cbn [reuse_load rload class_half]. rewrite Home.
  split; [repeat constructor|]. split; [constructor; [intros rt' h s; reflexivity|constructor]|].
  intros hs s t Run.
  assert (Move : decode_line (ins "mov" (class_suffix false)
    [reg (hreg_at r false); reg (reg_name "a" false)]) =
    Some (IMov S64 (SReg (home_register r)) RAX)) by (destruct r; reflexivity).
  unfold run_flow in Run. cbn [forward] in Run. unfold flow_step in Run.
  cbn [check_step ins] in Run. rewrite Move in Run.
  injection Run as <-. cbn [reuse_word reuse_reg]. rewrite Home.
  eexists. split; [reflexivity|]. split; [|now split].
  rewrite get_set_reg_same by reflexivity. unfold raw_address. now rewrite Z.add_0_r.
Qed.

Lemma lower_move rt hs cx p s t :
  run_flow rt hs (lower_load cx p "rcx") s = Some (None,t,[]) ->
  reuse_root cx p s = Some (get_reg S64 RCX t) /\
  get_reg S64 RAX t = get_reg S64 RAX s /\ bytes t = bytes s /\ mapped t = mapped s.
Proof.
  intro Run. destruct p as [n|n|g]; [|now injection Run as <- |discriminate].
  unfold lower_load, slot_load, with_slot in Run. unfold reuse_root, reuse_slot.
  destruct (slot cx (KLower (KTmp n))) as [off|]; [|discriminate].
  unfold run_flow in Run. cbn [forward] in Run. unfold flow_step in Run.
  cbn [check_step extra_step ins mem reg] in Run.
  change (decode_line _) with (decode_move S64 (mem (-off) "rbp") (reg "rcx")) in Run.
  unfold decode_move in Run.
  change (memory_operand (mem _ _)) with
    (if fits_signed S32 (-off) then Some (slot_operand off) else None) in Run.
  destruct (fits_signed S32 (-off)); [|discriminate].
  change (memory_operand (reg "rcx")) with (@None address) in Run.
  change (sized_register S64 (reg "rcx")) with (Some RCX) in Run.
  cbn [step] in Run. destruct (accessible _ _ _) in Run; [|discriminate].
  injection Run as <-. split; [|now repeat split].
  rewrite get_set_reg_same by reflexivity. now rewrite wrap_small by apply read_at_range.
Qed.

(** ## The moves before the shadow lookup

    We track the frame pointer through the address move so the
    second move reads the original root. The optional addition
    then leaves the root's register untouched. *)

Lemma load_frame em p : address_path RBP (reuse_load em p) RBP.
Proof.
  destruct em as [rc|cx].
  - destruct (path_load_memory rc p L "a" RAX RBP [] RBP (or_intror eq_refl)
      eq_refl eq_refl ltac:(discriminate) (path_nil RBP)) as [Path _].
    now rewrite app_nil_r in Path.
  - destruct (stack_load_path_memory cx p L "a" RAX RBP [] RBP (or_intror eq_refl)
      eq_refl eq_refl ltac:(discriminate) (path_nil RBP)) as [Path _].
    now rewrite app_nil_r in Path.
Qed.

Lemma offset_root delta : address_path RCX (offset_lines delta) RCX.
Proof.
  unfold offset_lines. destruct (delta =? 0); [constructor|].
  eapply path_move; [|constructor]. intros rt h s t Step.
  cbn [procedure_step ins] in Step. unfold flow_step in Step.
  cbn [check_step extra_step ins imm reg] in Step.
  change (decode_line _) with
    (match (if immediate_fits S64 delta then Some (SImm delta) else None) with
      | Some x => Some (IBinary BAdd S64 x RAX) | None => None end) in Step.
  destruct (immediate_fits S64 delta); [|discriminate].
  now injection Step as <-.
Qed.

Local Lemma move_register rt hs entry code s pc body n t k u r :
  address_path r body r -> placed_at code pc body ->
  arrives rt hs entry code s n (pc + List.length body)%nat t ->
  n = (k + List.length body)%nat -> arrives rt hs entry code s k pc u ->
  get_reg S64 r t = get_reg S64 r u.
Proof.
  intros Path Here Seen Count Start.
  destruct (arrival_pair _ _ _ _ _ _ _ _ _ _ _ Path Here Seen _ _ Path)
    as (j & v & Num & At & Value & _).
  assert (j = k) by lia. subst j.
  now rewrite (arrival_state _ _ _ _ _ _ _ _ _ _ At Start) in Value.
Qed.

Local Lemma lower_arrival rt hs entry code s pc cx p n t :
  let body := lower_load cx p "rcx" in
  placed_at code pc body ->
  arrives rt hs entry code s n (pc + List.length body)%nat t ->
  exists k u, n = (k + List.length body)%nat /\ arrives rt hs entry code s k pc u /\
    reuse_root cx p u = Some (get_reg S64 RCX t) /\
    get_reg S64 RAX t = get_reg S64 RAX u /\ bytes t = bytes u /\ mapped t = mapped u.
Proof.
  intros body Here Seen.
  assert (Shape : Forall instruction_only body /\ Forall shared_line body).
  { unfold body, lower_load, slot_load, with_slot.
    destruct p as [x| |]; [destruct (slot cx (KLower (KTmp x)))| |].
    all: split; [repeat constructor|constructor; [intros rt' h s'; reflexivity|constructor]]. }
  destruct (arrival_instructions _ _ _ _ _ _ _ _ _ Here (proj1 Shape) (proj2 Shape) Seen)
    as (k & u & Count & At & Run).
  exists k,u. split; [exact Count|]. split; [exact At|].
  exact (lower_move _ _ _ _ _ _ Run).
Qed.

Definition pointer_reuse_setup em p delta :=
  reuse_load em p ++ lower_load (reuse_context em) p "rcx" ++ offset_lines delta.

Theorem arrival_reuse_pointer rt hs entry code s pc em p delta n t :
  let setup := pointer_reuse_setup em p delta in
  placed_at code pc setup ->
  arrives rt hs entry code s n (pc + List.length setup)%nat t ->
  exists k u a, n = (k + List.length setup)%nat /\ arrives rt hs entry code s k pc u /\
    reuse_word rt em p u = Some a /\ get_reg S64 RAX t = raw_address a delta /\
    reuse_root (reuse_context em) p u = Some (get_reg S64 RCX t) /\
    bytes t = bytes u /\ mapped t = mapped u.
Proof.
  intros setup Here Seen. unfold setup, pointer_reuse_setup in *.
  destruct (placed_split _ _ _ _ Here) as (Load & Both).
  destruct (placed_split _ _ _ _ Both) as (Lower & Add).
  rewrite !List.length_app, !Nat.add_assoc in Seen.
  destruct (arrival_move _ _ _ _ _ _ _ _ _ _ _ (offset_move rt delta) Add Seen)
    as (i & v & a' & Later & At & Input & Address & B & M).
  pose proof (move_register _ _ _ _ _ _ _ _ _ _ _ _ (offset_root delta)
    Add Seen Later At) as KeepRoot.
  destruct (lower_arrival _ _ _ _ _ _ _ _ _ _ Lower At)
    as (j & w & Middle & From & Root & Same & B' & M').
  destruct (arrival_move _ _ _ _ _ _ _ _ _ _ _ (reuse_reload rt em p) Load From)
    as (k & u & a & Earlier & Start & Word & Loaded & B'' & M'').
  pose proof (move_register _ _ _ _ _ _ _ _ _ _ _ _ (load_frame em p)
    Load From Earlier Start) as KeepFrame.
  injection Input as <-. rewrite Same, Loaded in Address.
  exists k,u,a. split; [rewrite !List.length_app; lia|]. split; [exact Start|].
  split; [exact Word|]. split.
  - rewrite Address. unfold raw_address. rewrite Z.add_0_r.
    now rewrite Z.add_mod_idemp_l by discriminate.
  - rewrite KeepRoot, <- (root_frame _ p _ _ B'' KeepFrame). split; [exact Root|].
    split; congruence.
Qed.
