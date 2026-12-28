(** The procedure audit follows input words through ordinary
    moves, pointer arithmetic and stack operations. A reload
    can recover the origin of a saved register. We show that
    the machine reads the intended stack word before using
    this fact.

    This pass updates register facts only. A separate pass
    accounts for the bytes that the instruction can write. *)

From Stdlib Require Import List ZArith Bool Lia.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditState Amd64AuditFacts
  Amd64AuditTransfer.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Tracking a register result

    For an ordinary integer instruction we keep an origin
    when we can compute the result from a known word. Every
    other integer instruction forgets the registers in its
    write set. *)

Definition address_origin a addr :=
  offset_origin (known_reg a (address_base addr)) (address_displacement addr).

Definition load_origin a addr :=
  match address_origin a addr with
  | Some (Origin RSP d) => known_slot a d
  | _ => None
  end.

Definition tracked_result i a :=
  match i with
  | IMov S64 (SReg src) dst => Some (dst,known_reg a src)
  | ILoad S64 addr dst => Some (dst,load_origin a addr)
  | IBinary BAdd S64 (SImm n) dst => Some (dst,offset_origin (known_reg a dst) n)
  | IBinary BSub S64 (SImm n) dst => Some (dst,offset_origin (known_reg a dst) (-n))
  | _ => None
  end.

Definition ordinary_registers i a :=
  match tracked_result i a with
  | Some (dst,value) => remember_reg a dst value
  | None => forget a (writes i)
  end.

Definition caller_saved := [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11].

Definition update_registers op a :=
  match op with
  | Ordinary i => ordinary_registers i a
  | Push => remember_reg a RSP (offset_origin (known_reg a RSP) (-8))
  | Leave => remember_reg (forget a [RBP]) RSP (offset_origin (known_reg a RBP) 8)
  | Return => remember_reg a RSP (offset_origin (known_reg a RSP) 8)
  | Invoke _ => forget a caller_saved
  | Lea addr dst => remember_reg a dst (address_origin a addr)
  | Rip _ dst | IndexedLoad _ _ dst | IndexedLea _ _ dst => forget a [dst]
  | Exchange _ _ _ => forget a [RAX]
  | Overflow | Fail | Trap | IndexedStore _ _ _ | CompareZero _ | Jump _ _ | CompareMemory _ _ | TestByte _ _
  | Immediate _ _ _ | Extended _ _ => a
  end.

Lemma update_registers_slots op a :
  slots (update_registers op a) = slots a.
Proof.
  destruct op; try reflexivity. unfold update_registers, ordinary_registers.
  destruct (tracked_result _ _) as [[dst value]|]; reflexivity.
Qed.

Lemma update_registers_inside depth op a :
  slots_inside depth a -> slots_inside depth (update_registers op a).
Proof. unfold slots_inside. now rewrite update_registers_slots. Qed.

(** ## The address of a reload

    A slot lies below the entry stack pointer. Its lower
    bound rules out underflow, and its upper bound keeps
    the sum below the largest machine address. *)

Lemma address_origin_sound s v a addr o :
  holds s v a -> address_origin a addr = Some o ->
  effective_address addr v = word_of s o.
Proof.
  intros Valid Known.
  exact (offset_origin_sound _ _ _ (address_base addr) (address_displacement addr) _ Valid Known).
Qed.

Lemma load_origin_sound s v a addr o depth :
  holds s v a -> slots_inside depth a -> depth <= get_reg S64 RSP s ->
  load_origin a addr = Some o ->
  read_at S64 (bytes v) (effective_address addr v) = word_of s o.
Proof.
  intros Valid Inside Limit. unfold load_origin.
  destruct (address_origin a addr) as [[r d]|] eqn:Known; [|discriminate].
  destruct r; try discriminate. intro Slot.
  pose proof (known_slot_inside _ _ _ _ Inside Slot) as Bounds.
  rewrite (address_origin_sound _ _ _ _ _ Valid Known). cbn [word_of].
  rewrite wrap_small by (pose proof (get_reg_range S64 RSP s); lia).
  exact (known_slot_sound _ _ _ _ _ Valid Slot).
Qed.

(** ## Ordinary instructions

    The machine model already proves that each instruction
    preserves registers outside its write set. For the four
    cases that introduce a new origin, we check the exact
    word written to the destination. *)

Local Lemma forgotten_regs s v t a written :
  holds s v a -> kept_regs v t written ->
  forall r o, known_reg (forget a written) r = Some o -> get_reg S64 r t = word_of s o.
Proof.
  intros Valid Keep r o Known. apply forget_reg in Known as [Other At].
  rewrite (Keep r Other). exact (holds_reg _ _ _ Valid _ _ At).
Qed.

Local Lemma remembered_reg s v t a dst value :
  holds s v a -> kept_regs v t [dst] ->
  (forall o, value = Some o -> get_reg S64 dst t = word_of s o) ->
  forall r o, known_reg (remember_reg a dst value) r = Some o -> get_reg S64 r t = word_of s o.
Proof.
  intros Valid Keep New r o Known. cbn [known_reg remember_reg] in Known.
  destruct (gpr_eqb r dst) eqn:Same.
  - apply gpr_eqb_eq in Same as ->. exact (New o Known).
  - rewrite Keep; [exact (holds_reg _ _ _ Valid _ _ Known)|].
    intros [->|[]]. now rewrite gpr_eqb_refl in Same.
Qed.

Local Lemma tracked_result_sound h i v t a s depth dst value :
  holds s v a -> step h i v = Next t ->
  slots_inside depth a -> depth <= get_reg S64 RSP s ->
  tracked_result i a = Some (dst,value) ->
  writes i = [dst] /\
  forall o, value = Some o -> get_reg S64 dst t = word_of s o.
Proof.
  intros Valid Step Inside Limit Tracked.
  destruct i as [z src r|z addr r| | | | |op z src r| | | | | | | | | | | |]; try discriminate Tracked.
  - destruct z,src; try discriminate Tracked. injection Tracked as <- <-.
    split; [reflexivity|]. intros o Known. injection Step as <-.
    rewrite get_set_reg_same by reflexivity. cbn [source_value].
    rewrite wrap_small by apply get_reg_range. exact (holds_reg _ _ _ Valid _ _ Known).
  - destruct z; try discriminate Tracked. injection Tracked as <- <-.
    split; [reflexivity|]. intros o Known.
    cbn [step] in Step. destruct (accessible _ _ _) in Step; [|discriminate].
    injection Step as <-. rewrite get_set_reg_same by reflexivity.
    rewrite wrap_small by apply read_at_range.
    exact (load_origin_sound _ _ _ _ _ _ Valid Inside Limit Known).
  - destruct op; try discriminate Tracked;
      destruct z,src; try discriminate Tracked; injection Tracked as <- <-;
      (split; [reflexivity|]); intros o Known; injection Step as <-;
      rewrite get_reg_set_flags, get_set_reg_same by reflexivity;
      cbn [source_value binary_value]; rewrite wrap_wrap.
    + rewrite wrap_add_r. eapply offset_origin_sound; eassumption.
    + rewrite wrap_sub_r. eapply offset_origin_sound; eassumption.
Qed.

Lemma ordinary_register_effect h i v t a s depth :
  holds s v a -> step h i v = Next t ->
  slots_inside depth a -> depth <= get_reg S64 RSP s ->
  forall r o, known_reg (ordinary_registers i a) r = Some o -> get_reg S64 r t = word_of s o.
Proof.
  intros Valid Step Inside Limit.
  assert (Kept : kept_regs v t (writes i)).
  { intros r Other. unfold get_reg. now rewrite (step_frame _ _ _ _ _ Step Other). }
  unfold ordinary_registers. destruct (tracked_result i a) as [[dst value]|] eqn:Tracked.
  - destruct (tracked_result_sound _ _ _ _ _ _ _ _ _ Valid Step Inside Limit Tracked)
      as [Written New]. rewrite Written in Kept.
    exact (remembered_reg _ _ _ _ _ _ Valid Kept New).
  - exact (forgotten_regs _ _ _ _ _ Valid Kept).
Qed.

(** ## Stack instructions

    A push subtracts eight bytes from the current stack pointer.
    A return adds eight. On [Leave] the processor instead starts
    from the frame pointer before the pop. *)

Local Lemma changed_one z dst bits v :
  kept_regs v (set_reg z dst bits v) [dst].
Proof.
  intros q Other. apply get_set_reg_other. intros ->. apply Other. now left.
Qed.

Local Lemma stack_adjust s v t a delta :
  holds s v a -> kept_regs v t [RSP] ->
  get_reg S64 RSP t = wrap S64 (get_reg S64 RSP v + delta) ->
  forall r o,
    known_reg (remember_reg a RSP (offset_origin (known_reg a RSP) delta)) r = Some o ->
    get_reg S64 r t = word_of s o.
Proof.
  intros Valid Kept Adjust. apply (remembered_reg _ _ _ _ _ _ Valid Kept).
  intros o Known. rewrite Adjust. exact (offset_origin_sound _ _ _ _ _ _ Valid Known).
Qed.

Local Lemma leave_registers s v a saved :
  let base := get_reg S64 RBP v in
  let t := set_reg S64 RSP (base + 8) (set_reg S64 RBP saved v) in
  holds s v a ->
  forall r o, known_reg (update_registers Leave a) r = Some o -> get_reg S64 r t = word_of s o.
Proof.
  intros base t Valid.
  assert (After : holds s (set_reg S64 RBP saved v) (forget a [RBP])).
  { eapply forget_sound; [exact Valid|apply changed_one|apply kept_slots_same; reflexivity]. }
  apply (remembered_reg _ _ _ _ _ _ After (changed_one _ _ _ _)).
  intros o Known. unfold t. rewrite get_set_reg_same by reflexivity.
  exact (offset_origin_sound _ _ _ _ _ _ Valid Known).
Qed.

(** ## Other machine instructions

    An exchange can change the accumulator when its comparison
    fails. An x87 memory transfer can change the floating stack,
    but leaves the integer registers untouched. *)

Local Lemma exchange_registers h z p src v :
  kept_regs v (cmpxchg_state h z p src v) [RAX].
Proof.
  intros r Other. unfold cmpxchg_state. rewrite get_reg_set_flags.
  destruct (_ =? _) eqn:Equal; [reflexivity|]. exact (changed_one _ _ _ _ r Other).
Qed.

Local Lemma extended_registers write p v t :
  x87_transfer write p v = Some t -> regs t = regs v.
Proof.
  unfold x87_transfer. destruct (x87_mapped _ _); [|discriminate].
  destruct write.
  - destruct (x87 v) as [|word tail]; [discriminate|].
    destruct (x87_room _); [|discriminate]. intro Step. now injection Step as <-.
  - destruct (x87_room _); [|discriminate]. intro Step. now injection Step as <-.
Qed.

Theorem register_effect rt h op v act t a s depth :
  holds s v a -> audit_step rt h op v = Some (act,t) ->
  (forall name, op <> Invoke name) ->
  slots_inside depth a -> depth <= get_reg S64 RSP s ->
  forall r o, known_reg (update_registers op a) r = Some o -> get_reg S64 r t = word_of s o.
Proof.
  intros Valid Step NoCall Inside Limit.
  destruct op as [i| | | | | |name|cc label|src addr|n addr|addr dst|name dst|
                  z n addr|z src addr|write addr|addr index dst|addr index dst| |addr index src|addr]; cbn [audit_step] in Step.
  - destruct (step h i v) as [u|fault] eqn:Run; [|discriminate].
    injection Step as _ <-. exact (ordinary_register_effect _ _ _ _ _ _ _ Valid Run Inside Limit).
  - destruct (accessible _ _ _); [|discriminate]. injection Step as _ <-.
    apply (stack_adjust _ _ _ _ _ Valid).
    + intros q Other. rewrite get_set_reg_other; [reflexivity|].
      intros ->. apply Other. now left.
    + rewrite get_set_reg_same by reflexivity. apply wrap_wrap.
  - destruct (accessible _ _ _); [|discriminate]. injection Step as _ <-.
    apply leave_registers. exact Valid.
  - destruct (accessible _ _ _); [|discriminate]. injection Step as _ <-.
    apply (stack_adjust _ _ _ _ _ Valid); [apply changed_one|].
    apply get_set_reg_same. reflexivity.
  - injection Step as _ <-. exact (holds_reg _ _ _ Valid).
  - injection Step as _ <-. exact (holds_reg _ _ _ Valid).
  - exact (False_rect _ (NoCall name eq_refl)).
  - injection Step as _ <-. exact (holds_reg _ _ _ Valid).
  - destruct (accessible _ _ _); [|discriminate]. injection Step as _ <-.
    exact (holds_reg _ _ _ Valid).
  - destruct (_ && _); [|discriminate]. injection Step as _ <-.
    exact (holds_reg _ _ _ Valid).
  - injection Step as _ <-.
    apply (remembered_reg _ _ _ _ _ _ Valid (changed_one _ _ _ _)).
    intros o Known. rewrite get_set_reg_same, wrap_small by
      first [reflexivity|unfold effective_address; apply wrap_range].
    exact (address_origin_sound _ _ _ _ _ Valid Known).
  - destruct (symbol_address rt name) as [p|]; [|discriminate]. injection Step as _ <-.
    apply (forgotten_regs _ _ _ _ _ Valid). apply changed_one.
  - destruct (_ && _); [|discriminate]. injection Step as _ <-.
    exact (holds_reg _ _ _ Valid).
  - destruct (accessible _ _ _); [|discriminate]. injection Step as _ <-.
    apply (forgotten_regs _ _ _ _ _ Valid). apply exchange_registers.
  - destruct (x87_transfer _ _ _) as [u|] eqn:Move; [|discriminate].
    injection Step as _ <-. intros r o Known. unfold get_reg.
    rewrite (extended_registers _ _ _ _ Move). exact (holds_reg _ _ _ Valid _ _ Known).
  - destruct (accessible _ _ _); [|discriminate]. injection Step as _ <-.
    apply (forgotten_regs _ _ _ _ _ Valid). apply changed_one.
  - injection Step as _ <-. apply (forgotten_regs _ _ _ _ _ Valid). apply changed_one.
  - discriminate.
  - destruct (accessible _ _ _); [|discriminate]. injection Step as _ <-.
    exact (holds_reg _ _ _ Valid).
  - destruct (accessible _ _ _); [|discriminate]. injection Step as _ <-.
    exact (holds_reg _ _ _ Valid).
Qed.

(** A helper can return arbitrary words in the caller-saved
    registers. We ask its contract to preserve the others. *)

Lemma register_effect_call name v t a s :
  holds s v a -> kept_regs v t caller_saved ->
  forall r o, known_reg (update_registers (Invoke name) a) r = Some o ->
    get_reg S64 r t = word_of s o.
Proof. exact (forgotten_regs _ _ _ _ _). Qed.

Lemma register_effect_all rt h op v act t a s depth :
  holds s v a -> audit_step rt h op v = Some (act,t) ->
  (forall name, op = Invoke name -> kept_regs v t caller_saved) ->
  slots_inside depth a -> depth <= get_reg S64 RSP s ->
  forall r o, known_reg (update_registers op a) r = Some o -> get_reg S64 r t = word_of s o.
Proof.
  intros Valid Step Calls Inside Limit.
  assert (Kind : (forall name, op <> Invoke name) \/ exists name, op = Invoke name)
    by (destruct op; first [left; intros; discriminate|right; eexists; reflexivity]).
  destruct Kind as [Other|[name ->]].
  - exact (register_effect _ _ _ _ _ _ _ _ _ Valid Step Other Inside Limit).
  - exact (register_effect_call _ _ _ _ _ Valid (Calls name eq_refl)).
Qed.

(** ## Dependence on stack facts

    A full word load can read an origin from the stack.
    For every other instruction, states that agree on all
    register origins also agree on the new register origins. *)

Local Lemma tracked_nonload i a b :
  (forall addr dst, i <> ILoad S64 addr dst) ->
  (forall r, known_reg a r = known_reg b r) ->
  tracked_result i a = tracked_result i b.
Proof.
  intros NotLoad Equal.
  destruct i as [z src r|z addr r| | | | |op z src r| | | | | | | | | | | |]; try reflexivity.
  - destruct z,src; cbn [tracked_result]; now try rewrite Equal.
  - destruct z; try reflexivity. exact (False_rect _ (NotLoad addr r eq_refl)).
  - destruct op; try reflexivity; destruct z,src; cbn [tracked_result]; now try rewrite Equal.
Qed.

Theorem update_registers_nonload op a b :
  (forall addr dst, op <> Ordinary (ILoad S64 addr dst)) ->
  (forall r, known_reg a r = known_reg b r) ->
  forall r, known_reg (update_registers op a) r = known_reg (update_registers op b) r.
Proof.
  intros NotLoad Equal r.
  destruct op as [i| | | | | | | | | | | | | | | | | | |];
    cbn [update_registers remember_reg forget known_reg]; try unfold address_origin;
    try solve [now rewrite !Equal].
  assert (Other : forall addr dst, i <> ILoad S64 addr dst).
  { intros addr dst ->. exact (NotLoad addr dst eq_refl). }
  unfold ordinary_registers. rewrite (tracked_nonload i a b Other Equal).
  destruct (tracked_result i b) as [[q value]|]; cbn [remember_reg forget known_reg]; now rewrite Equal.
Qed.
