(** The compiled [count_down] loop saves the caller's address
    and [[lower]] word before the first iteration. We identify
    the slot and registers that must survive each poll. Under
    these conditions each store uses the caller's pointer and
    checks the current header, which may change between visits. *)

From Stdlib Require Import String List ZArith Bool Lia.
From Nanofil Require Import Maps Syntax Values Memory.
From Backend Require Import Asm Layout Regs Checks Compile Amd64Compiled
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Checks
  Amd64Flow Amd64Guarded Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64LoopAttempt Amd64LoopPredecessor Amd64LoopPointerEntry Amd64NativePolicy
  Amd64NativeHeader Amd64NativeRenew Amd64NativeTransfer Amd64ProcedureExamples
  Amd64ProcedureAgreement Amd64NativeReadBack Amd64NativeReuseExample
  Amd64NativeEntry Amd64ProcedureLoopExamples Amd64ProcedureLoopCount
  Amd64ProcedureLoopIRGuard Amd64Poll Amd64TraceDeterminism.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input of each check

    The generated loop copies R12 to RAX and loads the
    lower word into RCX. We can recover these inputs from
    an attempted store even if the store faults. The proof
    uses the header at this visit. *)

Definition count_context := mkCtx "count_down" nm_empty nm_empty 64 64 nm_empty.

Lemma count_guard_placed : placed_at repeat_code 26 count_guard.
Proof.
  destruct count_guard_position as [Code [Len _]].
  pose proof (placed_in_piece count_prefix count_guard count_tail) as Here.
  now rewrite <- Code, Len in Here.
Qed.

Definition count_slot s := effective_address (mkAddress RBP (-48)) s.

Definition count_lower s := read_at S64 (bytes s) (count_slot s).

Local Opaque repeat_code.

Local Lemma load_count_lower rt h s t :
  procedure_step rt h (ins "mov" "q" [mem (-48) "rbp";reg "rcx"]) s =
    Some (Continue None,t) ->
  t = set_reg S64 RCX (count_lower s) s.
Proof.
  intro Step.
  cbn [procedure_step ins mem reg] in Step.
  unfold flow_step, check_step in Step.
  change (decode_line _) with (Some (ILoad S64 (mkAddress RBP (-48)) RCX)) in Step.
  cbn [step] in Step. destruct (accessible S64 _ s); [|discriminate].
  now injection Step.
Qed.

Lemma loop_inputs rt hs entry s k v :
  arrives rt hs entry repeat_code s k 26 v ->
  get_reg S64 RAX v = get_reg S64 R12 v /\
  get_reg S64 RCX v = count_lower v.
Proof.
  intro Seen.
  assert (Load : nth_error repeat_code 25 =
    Some (ins "mov" "q" [mem (-48) "rbp";reg "rcx"])) by (vm_compute; reflexivity).
  assert (Move : nth_error repeat_code 24 =
    Some (ins "mov" "q" [reg "r12";reg "rax"])) by (vm_compute; reflexivity).
  destruct (arrives_predecessor _ _ _ _ _ _ 25 v _ _ _ Seen Load)
    as (i & u & _ & Before & Reload).
  destruct (arrives_predecessor _ _ _ _ _ _ 24 u _ _ _ Before Move)
    as (j & t & _ & _ & Copy).
  rewrite (load_count_lower _ _ _ _ Reload).
  split.
  - rewrite (get_set_reg_other S64 S64 RCX RAX), (get_set_reg_other S64 S64 RCX R12)
      by discriminate.
    change (Some (Continue None,set_reg S64 RAX (get_reg S64 R12 t) t) =
      Some (Continue None,u)) in Copy. injection Copy as <-.
    rewrite (get_set_reg_other S64 S64 RAX R12) by discriminate.
    rewrite get_set_reg_same by reflexivity. apply wrap_small, get_reg_range.
  - rewrite get_set_reg_same by reflexivity.
    rewrite wrap_small by apply read_at_range. reflexivity.
Qed.

Lemma loop_store_inputs rt hs entry s k v :
  arrives rt hs entry repeat_code s k 37 v ->
  get_reg S64 RAX v = get_reg S64 R12 v /\
  get_reg S64 RCX v = count_lower v /\
  native_policy v None 8 Write 1.
Proof.
  intro Seen.
  destruct (arrival_guard _ _ _ _ _ 26 count_context None 8 Write 1 k v
    count_guard_placed Seen) as (_ & u & At & Flow).
  assert (Span : supported_check 8 1) by (split; [lia|now left]).
  destruct (native_guard_passed _ _ _ _ _ _ _ _ _ _ Span Flow)
    as (_ & [Same [Mapped Keep]] & _ & Pass).
  destruct (loop_inputs _ _ _ _ _ _ At) as [Address Base].
  unfold count_lower, count_slot, effective_address, get_reg in *.
  cbn [address_base address_displacement] in *.
  rewrite (Keep RAX), (Keep R12), (Keep RCX), (Keep RBP), Same by discriminate.
  exact (conj Address (conj Base Pass)).
Qed.

Theorem every_count_attempt rt hs entry s k pc v l :
  arrives rt hs entry repeat_code s k pc v ->
  nth_error repeat_code pc = Some l -> through_rax l = true ->
  pc = 37%nat /\ l = count_store /\
  get_reg S64 RAX v = get_reg S64 R12 v /\
  get_reg S64 RCX v = count_lower v /\
  full_transfer rt (hs k pc) l v v S64 (mkAddress RAX 0) Write 1.
Proof.
  intros Seen Line Used.
  assert (Here : pc = 37%nat).
  { apply count_payload_pc. unfold payload_index. now rewrite Line. }
  subst pc. rewrite Amd64ProcedureLoopIRGuard.count_store_line in Line. injection Line as <-.
  destruct (loop_store_inputs _ _ _ _ _ _ Seen) as (Address & Base & Policy).
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Address|]. split; [exact Base|].
  apply full_transfer_decoded; try reflexivity;
    [discriminate|apply Amd64NativeReuseExample.through_rax_address|exact Policy].
Qed.

(** ## The saved arguments

    The function reserves a frame and copies RDX to the
    callee-saved register R12. It writes the incoming lower
    word to the slot 48 bytes below RBP. The slot is the
    prologue's final write. *)

Definition saved_count s := wrap S64 (entry_bp s + -48).

Definition loop_roots s t :=
  get_reg S64 RBP t = entry_bp s /\
  get_reg S64 R12 t = get_reg S64 RDX s /\
  read_at S64 (bytes t) (saved_count s) = get_reg S64 RCX s.

Local Definition setting_up s pc t :=
  get_reg S64 RCX t = get_reg S64 RCX s /\
  (if Nat.leb pc 19 then get_reg S64 RDX t else get_reg S64 R12 t) = get_reg S64 RDX s /\
  ((pc <= 6)%nat -> get_reg S64 RSP t =
    if Nat.eqb pc 6 then entry_bp s else get_reg S64 RSP s) /\
  ((7 <= pc)%nat -> get_reg S64 RBP t = entry_bp s) /\
  (pc = 21%nat -> read_at S64 (bytes t) (saved_count s) = get_reg S64 RCX s).

(** We compute a prefix of the actual compiler output, then
    take one case for each possible instruction. The evaluator
    leaves register and memory operations symbolic. *)
Module CountExecution.
Ltac count_line limit i l Line :=
  let At := fresh "Code" in
  assert (At : nth_error (firstn limit repeat_code) i = Some l)
    by (rewrite nth_error_firstn, (proj2 (Nat.ltb_lt i limit) ltac:(lia)); exact Line);
  clear Line;
  let code := eval vm_compute in (firstn limit repeat_code) in
  change (nth_error code i = Some l) in At;
  repeat lazymatch type of At with
  | nth_error (_ :: _) ?idx = _ =>
      destruct idx as [|i]; [injection At as <- |cbn [nth_error] in At]
  end; try lia.

Ltac run_count Step :=
  lazy -[set_reg get_reg read_at accessible set_flags binary_flags write_at
         set_bytes effective_address flags bytes binary_value wrap
         condition_holds symbol_address call_helper] in Step;
  repeat lazymatch type of Step with
  | context[accessible ?z ?a ?s] =>
      destruct (accessible z a s); [|discriminate Step]
  | context[symbol_address ?rt ?sym] =>
      destruct (symbol_address rt sym); [|discriminate Step]
  | context[condition_holds ?c ?f] =>
      destruct (condition_holds c f); [discriminate Step|]
  end;
  injection Step as <-.

End CountExecution.
Import CountExecution.

Local Lemma through_setup rt h s i l u v :
  (5 <= i < 21)%nat ->
  nth_error repeat_code i = Some l ->
  setting_up s i u ->
  procedure_step rt h l u = Some (Continue None,v) ->
  setting_up s (S i) v.
Proof.
  intros Bound Line (Base & Address & Sp & Bp & _) Step.
  count_line 21%nat i l Line.
  all: run_count Step.
  all: cbn [Nat.leb] in Address.
  all: try solve [repeat split;
    [exact Base|exact Address|lia|intros _; exact (Bp ltac:(lia))|lia]].
  - specialize (Sp ltac:(lia)). cbn [Nat.eqb] in Sp. rewrite Sp.
    repeat split; [exact Base|exact Address| |lia|lia].
    intros _. rewrite get_set_reg_same by reflexivity. apply wrap_wrap.
  - repeat split; [exact Base|exact Address|lia| |lia].
    intros _. rewrite get_set_reg_same by reflexivity.
    rewrite wrap_small by apply get_reg_range. exact (Sp ltac:(lia)).
  - repeat split; [exact Base| |lia|intros _; exact (Bp ltac:(lia))|lia].
    cbn [Nat.leb]. rewrite get_set_reg_same by reflexivity.
    rewrite wrap_small by apply get_reg_range. exact Address.
  - repeat split; [exact Base|exact Address|lia|intros _; exact (Bp ltac:(lia))|].
    intros _. cbn [bytes set_bytes]. unfold effective_address, saved_count.
    cbn [address_base address_displacement]. rewrite (Bp ltac:(lia)).
    rewrite read_write_at_same, wrap_small by apply get_reg_range. exact Base.
Qed.

(** ## The two internal jumps

    The fast path skips the slow poll. The back edge returns
    to the start of the body. Every other target lies beyond
    the loop, and the rest of the function has no way back. *)

Local Definition internal_edge pc :=
  match nth_error repeat_code pc with
  | Some l =>
      match branch_target l with
      | Some target =>
          match label_pc repeat_code target with
          | Some next =>
              if Nat.leb next 50
              then Nat.leb 21 pc && Nat.leb pc 50 &&
                   (Nat.eqb next 24 || Nat.eqb next 50)
              else true
          | None => true
          end
      | None => true
      end
  | None => true
  end.

Local Lemma inside_count rt h u v i l target pc :
  nth_error repeat_code i = Some l ->
  procedure_step rt h l u = Some (Continue (Some target),v) ->
  label_pc repeat_code target = Some pc ->
  (pc <= 50)%nat ->
  (21 <= i <= 50)%nat /\ (pc = 24 \/ pc = 50)%nat.
Proof.
  intros Line Step Dst Bound.
  assert (Safe : forallb internal_edge (seq 0 (List.length repeat_code)) = true)
    by (vm_compute; reflexivity).
  assert (Member : In i (seq 0 (List.length repeat_code))).
  { apply (proj2 (in_seq _ _ _)). cbn [Nat.add]. split; [lia|].
    apply (proj1 (nth_error_Some _ _)). rewrite Line. discriminate. }
  pose proof (proj1 (forallb_forall _ _) Safe i Member) as Valid.
  unfold internal_edge in Valid.
  rewrite Line, (procedure_target _ _ _ _ _ _ Step), Dst,
    (proj2 (Nat.leb_le _ _) Bound) in Valid.
  now rewrite !andb_true_iff, orb_true_iff, !Nat.eqb_eq, !Nat.leb_le in Valid.
Qed.

Local Lemma reaches_setup rt hs s k pc v :
  arrives rt hs repeat_entry repeat_code s k pc v ->
  (pc <= 20)%nat -> (5 <= pc)%nat /\ setting_up s pc v.
Proof.
  intro Seen.
  induction Seen as [i Entry|n i u name Prior IH At
    |n i u op sz args dst v next Prior IH At Step Next]; intro Bound.
  - assert (Start : label_pc repeat_code repeat_entry = Some 5%nat)
      by (vm_compute; reflexivity).
    rewrite Start in Entry. injection Entry as <-.
    repeat split; try reflexivity; lia.
  - destruct (IH ltac:(lia)) as [Lo Before]. split; [lia|].
    exact (through_setup rt (hs n i) _ i _ _ _ ltac:(lia) At Before eq_refl).
  - destruct dst as [target|].
    + pose proof (inside_count _ _ _ _ _ _ _ _ At Step Next ltac:(lia)). lia.
    + injection Next as <-.
      destruct (IH ltac:(lia)) as [Lo Before]. split; [lia|].
      exact (through_setup _ _ _ i _ _ _ ltac:(lia) At Before Step).
Qed.

Theorem count_entry_arguments rt hs s k t :
  arrives rt hs repeat_entry repeat_code s k 21 t -> loop_roots s t.
Proof.
  intro Seen.
  assert (Store : nth_error repeat_code 20 =
    Some (ins "mov" "q" [reg "rcx";mem (-48) "rbp"])) by (vm_compute; reflexivity).
  destruct (arrives_predecessor _ _ _ _ _ _ 20 t _ _ _ Seen Store)
    as (i & u & _ & Prior & Step).
  destruct (reaches_setup _ _ _ _ _ _ Prior ltac:(lia)) as [_ Before].
  destruct (through_setup _ _ _ 20 _ _ _ ltac:(lia) Store Before Step)
    as (_ & Address & _ & Base & Saved).
  exact (conj (Base ltac:(lia)) (conj Address (Saved eq_refl))).
Qed.

(** ## The frame across a back edge

    A payload write must miss the saved lower word if a
    later visit is to use the same pointer. A returning poll
    must preserve the frame pointer, the address register
    and that word. It can change the mapping, the header
    and any other memory. *)

Definition separate_count_slot s :=
  saved_count s + 8 <= get_reg S64 RDX s \/
  get_reg S64 RDX s + 8 <= saved_count s.

Definition count_poll rt s :=
  forall u t, call_helper rt poll_helper u = Some t ->
    get_reg S64 RBP u = entry_bp s ->
    get_reg S64 RBP t = get_reg S64 RBP u /\
    get_reg S64 R12 t = get_reg S64 R12 u /\
    read_at S64 (bytes t) (saved_count s) = read_at S64 (bytes u) (saved_count s).

(** On the slow path the machine writes the origin word
    just below the saved lower word. These slots remain
    distinct even if subtracting 56 wraps. *)
Lemma count_origin_apart p :
  let a := wrap S64 (p + -56) in
  let b := wrap S64 (p + -48) in
  b+8 <= a \/ a+8 <= b.
Proof.
  intros a b.
  assert (Next : b = wrap S64 (a+8)).
  { unfold a,b. rewrite wrap_add_l. f_equal. lia. }
  assert (Range : 0 <= a < size_modulus S64) by apply wrap_range.
  assert (Large : 16 < size_modulus S64) by (vm_compute; reflexivity).
  rewrite Next. destruct (Z_lt_ge_dec (a+8) (size_modulus S64)).
  - rewrite wrap_small by lia. lia.
  - assert (Low : wrap S64 (a+8) = a+8 - size_modulus S64).
    { unfold wrap. symmetry. apply Z.mod_unique with (q := 1); [left|]; lia. }
    rewrite Low. lia.
Qed.

Local Lemma through_body rt h s i l u dst v :
  (i = 37%nat -> separate_count_slot s) -> count_poll rt s ->
  (21 <= i <= 50)%nat ->
  nth_error repeat_code i = Some l ->
  loop_roots s u ->
  (i = 37%nat -> get_reg S64 RAX u = get_reg S64 R12 u) ->
  procedure_step rt h l u = Some (Continue dst,v) ->
  loop_roots s v.
Proof.
  intros Apart Poll Bound Line Roots Address Step.
  count_line 51%nat i l Line.
  all: try solve [run_count Step; subst v; exact Roots].
  - run_count Step. subst v. destruct Roots as (Bp & Addr & Saved).
    split; [exact Bp|]. split; [exact Addr|]. cbn [bytes set_bytes].
    rewrite Amd64NativeReuseExample.through_rax_address, (Address eq_refl), Addr.
    rewrite read_write_at_apart; [exact Saved|exact (Apart eq_refl)].
  - change (procedure_step rt h (ins0 "call" [plt poll_helper]) u =
      Some (Continue dst,v)) in Step.
    rewrite procedure_helper in Step by discriminate.
    destruct (call_helper rt poll_helper u) as [t|] eqn:Call; [|discriminate].
    injection Step as _ <-. destruct Roots as (Bp & Addr & Saved).
    destruct (Poll u t Call Bp) as (Base & Ptr & Slot).
    unfold loop_roots. now rewrite Base, Ptr, Slot.
  - run_count Step. subst v. destruct Roots as (Bp & Addr & Saved).
    split; [exact Bp|]. split; [exact Addr|]. cbn [bytes set_bytes].
    unfold effective_address. cbn [address_base address_displacement]. rewrite Bp.
    rewrite read_write_at_apart; [exact Saved|apply count_origin_apart].
Qed.

(** The induction runs over the actual execution. A successful
    store and both ways through the poll lead back to the same
    invariant. No iteration bound enters the statement. *)
Theorem loop_arguments rt hs s k pc v :
  separate_count_slot s ->
  count_poll rt s ->
  arrives rt hs repeat_entry repeat_code s k pc v ->
  (21 <= pc <= 50)%nat -> loop_roots s v.
Proof.
  intros Apart Poll Seen.
  induction Seen as [i Entry|n i u name Prior IH At
    |n i u op sz args dst v next Prior IH At Step Next]; intro Inside.
  - assert (Start : label_pc repeat_code repeat_entry = Some 5%nat)
      by (vm_compute; reflexivity).
    rewrite Start in Entry. injection Entry as <-. lia.
  - destruct (Nat.eq_dec (S i) 21) as [First|Later].
    + pose proof (ArriveLabel _ _ _ _ _ _ _ _ _ Prior At) as Here.
      rewrite First in Here. exact (count_entry_arguments _ _ _ _ _ Here).
    + exact (IH ltac:(lia)).
  - destruct (Nat.eq_dec next 21) as [First|Later].
    + subst next. eapply count_entry_arguments.
      eapply ArriveNext; eassumption.
    + assert (Body : (21 <= i <= 50)%nat).
      { destruct dst as [target|].
        - exact (proj1 (inside_count _ _ _ _ _ _ _ _ At Step Next (proj2 Inside))).
        - injection Next as <-. lia. }
      eapply (through_body _ _ _ _ _ _ _ _ (fun _ => Apart) Poll Body At (IH Body)); [|exact Step].
      intros ->. exact (proj1 (loop_store_inputs _ _ _ _ _ _ Prior)).
Qed.

Theorem count_store_arguments rt hs s k v :
  separate_count_slot s ->
  count_poll rt s ->
  arrives rt hs repeat_entry repeat_code s k 37 v ->
  get_reg S64 RAX v = get_reg S64 RDX s /\
  get_reg S64 RCX v = get_reg S64 RCX s /\
  native_policy v None 8 Write 1.
Proof.
  intros Apart Poll Seen.
  destruct (loop_store_inputs _ _ _ _ _ _ Seen) as (Address & Base & Policy).
  destruct (loop_arguments _ _ _ _ _ _ Apart Poll Seen ltac:(lia)) as (Bp & Addr & Saved).
  unfold count_lower, count_slot, effective_address in Base.
  cbn [address_base address_displacement] in Base.
  rewrite Bp in Base. rewrite Address, Addr, Base.
  exact (conj eq_refl (conj Saved Policy)).
Qed.

(** ## Revocation during a poll

    A poll can make the object read-only or mark it free.
    From the poll's return to the next check, the only write
    is to the origin slot. If that slot misses the flags byte,
    the processor cannot reach another payload store. *)

Definition count_flags s := effective_address (mkAddress RCX (-2)) s.

Definition denied_count s t :=
  Z.land (read_at S8 (bytes t) (count_flags s)) 6 <> 0.

Definition separate_count_flags s :=
  misses_word (wrap S64 (entry_bp s + -56)) (count_flags s).

Lemma count_flags_at_store rt hs s k v :
  separate_count_slot s -> count_poll rt s ->
  arrives rt hs repeat_entry repeat_code s k 37 v -> ~ denied_count s v.
Proof.
  intros Apart Poll Seen Denied.
  destruct (count_store_arguments _ _ _ _ _ Apart Poll Seen)
    as (_ & Base & _ & _ & _ & _ & Header).
  destruct (Header eq_refl) as [_ Cleared].
  apply Denied. unfold count_flags, effective_address in *.
  cbn [address_base address_displacement] in *. now rewrite Base in Cleared.
Qed.

Local Definition after_count_poll pc :=
  (24 <= pc < 37 \/ 47 <= pc <= 50)%nat.

Local Lemma through_denial rt h s i l u dst v :
  separate_count_flags s ->
  after_count_poll i ->
  nth_error repeat_code i = Some l ->
  loop_roots s u ->
  denied_count s u ->
  procedure_step rt h l u = Some (Continue dst,v) ->
  denied_count s v.
Proof.
  intros Apart Bound Line Roots Denied Step. unfold after_count_poll in Bound.
  count_line 51%nat i l Line.
  all: try solve [run_count Step; subst v; exact Denied].
  run_count Step. subst v. unfold denied_count. cbn [bytes set_bytes].
  unfold effective_address. cbn [address_base address_displacement]. rewrite (proj1 Roots).
  rewrite read_write_at_apart; [exact Denied|].
  unfold separate_count_flags, misses_word in Apart. cbn [size_bytes]. lia.
Qed.

Local Lemma after_count_poll_start rt hs s k t pc v :
  arrives rt hs repeat_entry repeat_code s k 47 t ->
  arrives rt hs repeat_entry repeat_code s k pc v ->
  t = v /\ pc = 47%nat.
Proof.
  intros Start Seen.
  destruct (Amd64TraceDeterminism.arrival_agreement _ _ _ _ _ _ _ _ _ _ Start Seen)
    as [Same Bounds].
  assert (Call : nth_error repeat_code 46 = Some (ins0 "call" [plt poll_helper]))
    by (vm_compute; reflexivity).
  assert (Next : nth_error repeat_code 47 =
    Some (ins "lea" "q" [rip ".Lcount_down..origin_c";reg "rax"])) by (vm_compute; reflexivity).
  pose proof (Bounds 46%nat _ _ _ Call). pose proof (Bounds 47%nat _ _ _ Next).
  split; [exact Same|lia].
Qed.

Local Lemma denial_persists rt hs s k t n pc v :
  separate_count_slot s -> count_poll rt s -> separate_count_flags s ->
  arrives rt hs repeat_entry repeat_code s k 47 t -> denied_count s t ->
  arrives rt hs repeat_entry repeat_code s n pc v ->
  (k <= n)%nat -> (pc <= 50)%nat -> after_count_poll pc /\ denied_count s v.
Proof.
  intros Apart Poll Flags Start Mark Seen.
  induction Seen as [i Entry|n i u name Prior IH At
    |n i u op sz args dst v next Prior IH At Step Next]; intros Later Bound.
  - assert (k = O) by lia. subst k.
    destruct (after_count_poll_start _ _ _ _ _ _ _ Start
      (ArriveEntry _ _ _ _ _ _ Entry)) as [Same ->].
    split; [unfold after_count_poll; lia|rewrite Same in Mark; exact Mark].
  - destruct (IH Later ltac:(lia)) as [Index Denied].
    assert (NotStore : S i <> 37%nat).
    { pose proof (ArriveLabel _ _ _ _ _ _ _ _ _ Prior At) as Here.
      intro Eq. rewrite Eq in Here. exact (count_flags_at_store _ _ _ _ _ Apart Poll Here Denied). }
    split; [unfold after_count_poll in *; lia|exact Denied].
  - pose proof (ArriveNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prior At Step Next) as Here.
    destruct (Nat.eq_dec k (S n)) as [Now|Earlier].
    + subst k. destruct (after_count_poll_start _ _ _ _ _ _ _ Start Here) as [Same ->].
      split; [unfold after_count_poll; lia|rewrite Same in Mark; exact Mark].
    + assert (Source : (i <= 50 /\ (next = S i \/ next = 24 \/ next = 50))%nat).
      { destruct dst as [target|].
        - destruct (inside_count _ _ _ _ _ _ _ _ At Step Next Bound) as [Range Dest]. lia.
        - injection Next as <-. lia. }
      destruct (IH ltac:(lia) (proj1 Source)) as [Index Denied].
      assert (Body : (21 <= i <= 50)%nat) by (unfold after_count_poll in Index; lia).
      pose proof (loop_arguments _ _ _ _ _ _ Apart Poll Prior Body) as Roots.
      pose proof (through_denial _ _ _ _ _ _ _ _ Flags Index At Roots Denied Step) as Remains.
      assert (NotStore : next <> 37%nat).
      { intros ->. exact (count_flags_at_store _ _ _ _ _ Apart Poll Here Remains). }
      split; [unfold after_count_poll in *; lia|exact Remains].
Qed.

Theorem revoked_after_count_poll rt hs s n u t k v :
  separate_count_slot s -> count_poll rt s -> separate_count_flags s ->
  arrives rt hs repeat_entry repeat_code s n 46 u ->
  call_helper rt poll_helper u = Some t ->
  denied_count s t ->
  (n < k)%nat ->
  ~ arrives rt hs repeat_entry repeat_code s k 37 v.
Proof.
  intros Apart Poll Flags Here Call Mark Later Seen.
  assert (Returned : arrives rt hs repeat_entry repeat_code s (S n) 47 t).
  { assert (Line : nth_error repeat_code 46 = Some (ins0 "call" [plt poll_helper]))
      by (vm_compute; reflexivity).
    eapply ArriveNext with (dst:=None); [exact Here|exact Line| |reflexivity].
    rewrite (procedure_helper rt _ poll_helper u) by discriminate. rewrite Call. reflexivity. }
  destruct (denial_persists _ _ _ _ _ _ _ _ Apart Poll Flags Returned Mark Seen Later ltac:(lia))
    as [After _]. unfold after_count_poll in After. lia.
Qed.
