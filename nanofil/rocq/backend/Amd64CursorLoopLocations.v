(** The loop keeps the address of the pointer in [%rbx]
    and the [[lower]] word in the frame. We check those
    locations at each line from the first check through
    the jump back to the body.

    The [[flight]] computes the address of the fourth byte.
    Its register has a shorter lifetime. The load replaces
    that address by the byte it reads. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64LoopAttempt Amd64NativeHeap
  Amd64AuditState Amd64AuditFacts Amd64AuditWorld Amd64AuditClaims Amd64AuditSpans
  Amd64AuditCheck Amd64AuditInterface Amd64Location Amd64LocationChoice
  Amd64LocationAgreement Amd64LocationSetup Amd64NativeReuseSetup Amd64NativeReuse
  Amd64NativeReuseSites Amd64NativeTransfer Amd64StaticUsesLines Amd64StaticUsesMap Amd64ReusePosition
  Amd64CursorProgress Amd64CursorPermission Amd64CursorLocation Amd64CursorTransfer Amd64CursorLoop.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The proposed locations

    The validator names the third instruction after
    renewal. The native checker sees the address setup
    immediately before the load. We check the connection
    between those positions in the actual allocation. *)

Definition repeat_byte_input :=
  LocationHint (TAtom "p") 0 (TAtom "p") 0 (PointerClaim (PmReg HRbx) 56 RDX 0 RCX).

Definition repeat_byte_flight :=
  LocationHint (TAtom "a") 7 (TAtom "p") 0 (PointerClaim (PmReg HR11) 56 RDX 3 RCX).

Definition repeat_byte_choice :=
  ALoad (TAtom "y") L (LdNarrow Ub) 3 (AtValue (Tmp (TAtom "p"))).

Definition repeat_byte_homes pl rc :=
  let check := check_hint repeat_byte_function pl rc repeat_byte_table in
  forallb (fun pc => check pc repeat_byte_input) (seq 26 44) &&
  check 54%nat repeat_byte_flight && check 55%nat repeat_byte_flight.

Definition read_loop_layout sy f :=
  match lower_function sy f with
  | Some pl =>
      match allocated_context sy f pl with
      | Some rc =>
          let spec := from_plan pl (rc_cx rc) in
          Some (bounds spec, symbol spec,
            option_map fst (located_lines sy f pl 1 3),
            reuse_offset (ReuseAllocated rc) (Tmp (TAtom "p")) repeat_byte_choice,
            repeat_byte_homes pl rc)
      | None => None
      end
  | None => None
  end.


Lemma repeat_byte_selected :
  read_loop_layout repeat_byte_symbols repeat_byte_function =
    Some (repeat_byte_bounds, repeat_byte_entry, Some 54%nat, 1%nat, true) /\
  claims_at repeat_byte_table 54 repeat_byte_input repeat_byte_fact [] = true.
Proof. vm_compute. now split. Qed.

Local Lemma split_selection a e i l b :
  Some (a,e,i,l,b) = Some (repeat_byte_bounds, repeat_byte_entry, Some 54%nat, 1%nat, true) ->
  a = repeat_byte_bounds /\ e = repeat_byte_entry /\ i = Some 54%nat /\
  l = 1%nat /\ b = true.
Proof. intro H. injection H as -> -> -> -> ->. now repeat split. Qed.

Local Lemma read_loop_plan sy f :
  read_loop_layout sy f = Some (repeat_byte_bounds, repeat_byte_entry, Some 54%nat, 1%nat, true) ->
  exists pl rc, lower_function sy f = Some pl /\
    allocated_context sy f pl = Some rc /\
    bounds (from_plan pl (rc_cx rc)) = repeat_byte_bounds /\
    symbol (from_plan pl (rc_cx rc)) = repeat_byte_entry /\
    option_map fst (located_lines sy f pl 1 3) =
      Some 54%nat /\
    reuse_offset (ReuseAllocated rc) (Tmp (TAtom "p")) repeat_byte_choice = 1%nat /\
    repeat_byte_homes pl rc = true.
Proof.
  unfold read_loop_layout. intro Layout.
  destruct (lower_function _ _) as [pl|] eqn:Lower; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:Context; [|discriminate].
  exists pl,rc. split; [reflexivity|]. split; [exact Context|].
  exact (split_selection _ _ _ _ _ Layout).
Qed.

Theorem repeat_byte_plan :
  exists pl rc, lower_function repeat_byte_symbols repeat_byte_function = Some pl /\
    allocated_context repeat_byte_symbols repeat_byte_function pl = Some rc /\
    bounds (from_plan pl (rc_cx rc)) = repeat_byte_bounds /\
    symbol (from_plan pl (rc_cx rc)) = repeat_byte_entry /\
    option_map fst (located_lines repeat_byte_symbols repeat_byte_function pl 1 3) =
      Some 54%nat /\
    reuse_offset (ReuseAllocated rc) (Tmp (TAtom "p")) repeat_byte_choice = 1%nat /\
    repeat_byte_homes pl rc = true.
Proof. exact (read_loop_plan repeat_byte_symbols repeat_byte_function (proj1 repeat_byte_selected)). Qed.

Lemma repeat_byte_rows :
  location_table repeat_byte_bounds repeat_byte_code repeat_byte_entry repeat_byte_table.
Proof. exact (abi_location_table _ _ _ _ _ (proj1 repeat_byte_certificate)). Qed.

Lemma repeat_byte_hint pl rc pc :
  repeat_byte_homes pl rc = true -> (26 <= pc <= 69)%nat ->
  check_hint repeat_byte_function pl rc repeat_byte_table pc repeat_byte_input = true.
Proof.
  intros Homes Pc. unfold repeat_byte_homes in Homes.
  apply andb_true_iff in Homes as [Both _]. apply andb_true_iff in Both as [Input _].
  rewrite forallb_forall in Input. apply Input, in_seq. lia.
Qed.

(** ## The address and the saved capability

    At the join we can reach the same instruction
    from the store or the poll. We recover the pointer
    from the location table on either path. *)

Record repeat_byte_state w v : Prop := {
  loop_intact : intact repeat_byte_bounds w v;
  loop_frame : get_reg S64 RBP v = sp w - 8;
  loop_address : get_reg S64 RBX v = get_reg S64 RDX (initial w);
  loop_lower : read_at S64 (bytes v) (get_reg S64 RBP v - 56) = get_reg S64 RCX (initial w);
  loop_root : native_root (objects w) (read_only w)
    (read_at S64 (bytes v) (get_reg S64 RBP v - 56)) (authority w RCX)
}.

Theorem repeat_byte_live w rt hs tick pc v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  (26 <= pc <= 69)%nat ->
  arrives rt hs repeat_byte_entry repeat_byte_code (initial w) tick pc v ->
  repeat_byte_state w v.
Proof.
  intros Layout Poll Pc Seen.
  destruct repeat_byte_plan as (pl & rc & Lower & _ & Bounds & Entry & _ & _ & Homes).
  pose proof (measure_hint _ _ _ rc repeat_byte_code repeat_byte_table pc repeat_byte_input Lower)
    as Hint.
  cbv zeta in Hint. rewrite Bounds, Entry in Hint.
  destruct (Hint repeat_byte_rows (repeat_byte_hint _ _ _ Homes Pc) w rt hs Layout Poll _ _ Seen)
    as (_ & _ & Actual & Root).
  constructor.
  - exact (proj1 (repeat_byte_abi _ _ _ Layout Poll _ _ _ Seen)).
  - exact (location_base _ _ _ _ Actual).
  - exact (eq_trans (location_address _ _ _ _ Actual) (input_word w RDX)).
  - exact (location_lower _ _ _ _ Actual).
  - exact Root.
Qed.

Lemma repeat_byte_displaced w rt hs tick pc v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  (pc = 54%nat \/ pc = 55%nat) ->
  arrives rt hs repeat_byte_entry repeat_byte_code (initial w) tick pc v ->
  get_reg S64 R11 v = raw_address (get_reg S64 RDX (initial w)) 3 /\
  read_at S64 (bytes v) (get_reg S64 RBP v - 56) = get_reg S64 RCX (initial w).
Proof.
  intros Layout Poll Pc Seen.
  destruct repeat_byte_plan as (pl & rc & Lower & _ & Bounds & Entry & _ & _ & Homes).
  apply andb_true_iff in Homes as [Both Last]. apply andb_true_iff in Both as [_ First].
  assert (At : check_hint repeat_byte_function pl rc repeat_byte_table pc repeat_byte_flight = true).
  { destruct Pc as [->| ->]; assumption. }
  destruct (hint_checks _ _ _ _ _ _ _ Lower At) as (_ & _ & Claim).
  pose proof (locations_at_sound _ _ _ _ _ _ repeat_byte_rows Claim _ _ _
    Layout Poll _ _ Seen) as Actual.
  exact (conj (location_address _ _ _ _ Actual) (location_lower _ _ _ _ Actual)).
Qed.

Definition repeat_byte_reg pc r input :=
  match nth_error repeat_byte_table pc with
  | Some (Some k) => has_origin (Origin input 0) (known_reg (words k) r)
  | _ => false
  end.

Lemma repeat_byte_input_reg w rt hs tick pc v r input :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  arrives rt hs repeat_byte_entry repeat_byte_code (initial w) tick pc v ->
  repeat_byte_reg pc r input = true ->
  get_reg S64 r v = get_reg S64 input (initial w).
Proof.
  intros Layout Poll Seen Check.
  destruct (repeat_byte_rows _ _ _ Layout Poll _ _ _ Seen) as (k & At & _ & Known & _).
  unfold repeat_byte_reg in Check. rewrite At in Check. apply has_origin_eq in Check.
  exact (eq_trans (holds_reg _ _ _ Known _ _ Check) (input_word w input)).
Qed.

Lemma repeat_byte_guard_pair w rt hs tick pc v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  arrives rt hs repeat_byte_entry repeat_byte_code (initial w) tick pc v ->
  (pc = 28%nat \/ pc = 39%nat \/ pc = 43%nat \/ pc = 52%nat) ->
  get_reg S64 RAX v = get_reg S64 RDX (initial w) /\
  get_reg S64 RCX v = get_reg S64 RCX (initial w).
Proof.
  intros Layout Poll Seen Pc.
  assert (Inputs : repeat_byte_reg pc RAX RDX && repeat_byte_reg pc RCX RCX = true).
  { destruct Pc as [->|[->|[->| ->]]]; vm_compute; reflexivity. }
  apply andb_true_iff in Inputs as [Address Base].
  exact (conj (repeat_byte_input_reg _ _ _ _ _ _ _ _ Layout Poll Seen Address)
    (repeat_byte_input_reg _ _ _ _ _ _ _ _ Layout Poll Seen Base)).
Qed.

(** ## The byte on every visit

    The preceding word read renews the span that
    covers the byte. We recover that exact span at
    the address setup and apply the cursor theorem to
    the emitted zero-extending load. *)

Definition repeat_byte_load := ins "movzb" "l" [mem 0 "rax";reg "r11d"].

Local Lemma lowered_lines sy f pl code :
  lower_function sy f = Some pl -> item_code_allocated sy (IFunc f) = Some code ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code.
Proof. unfold item_code_allocated. intros Lower. now rewrite Lower. Qed.

Local Lemma repeat_byte_line :
  nth_error repeat_byte_code (54 + 1) = Some repeat_byte_load.
Proof. vm_compute. reflexivity. Qed.

Local Opaque repeat_byte_code repeat_byte_table repeat_byte_symbols.

Theorem repeat_byte_authority w rt hs tick v :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  arrives rt hs repeat_byte_entry repeat_byte_code (initial w) tick 55 v ->
  repeat_byte_state w v /\
  get_reg S64 R11 v = raw_address (get_reg S64 RDX (initial w)) 3 /\
  get_reg S64 RAX v = get_reg S64 R11 v /\
  cursor_grant (objects w) (mkPtr (get_reg S64 RDX (initial w)) (authority w RCX))
    (get_reg S64 RCX (initial w)) (get_reg S64 RAX v) (XLoad (LdNarrow Ub)) Read /\
  cursor_payload repeat_byte_bounds w rt (hs tick 55%nat) repeat_byte_load v RCX S8
    (mkAddress RAX 0) Read 1.
Proof.
  intros Layout Poll Seen.
  destruct repeat_byte_plan as (pl & rc & Lower & Alloc & Bounds & Entry & Found & Steps & Homes).
  destruct repeat_byte_checked as (_ & Valid & Witness).
  pose proof (lowered_lines _ _ _ _ Lower (proj2 (proj2 repeat_byte_compiled))) as Emit.
  assert (Context : cursor_emitter repeat_byte_symbols repeat_byte_function pl =
    Some (ReuseAllocated rc)).
  { unfold cursor_emitter. change (setjmp_func repeat_byte_function) with false.
    now rewrite Alloc. }
  pose proof (checked_cursor_scalar repeat_byte_symbols repeat_byte_module repeat_byte_function
    pl repeat_byte_code 1 repeat_byte_body 3 repeat_byte_read repeat_byte_tail (TAtom "chk1")
    (XLoad (LdNarrow Ub)) 3 Read repeat_byte_fact [] repeat_byte_input rc repeat_byte_choice
    54 S8 repeat_byte_table Valid (or_introl eq_refl) eq_refl eq_refl eq_refl eq_refl Witness
    Lower Emit eq_refl Context Found eq_refl eq_refl) as Cursor.
  cbv zeta in Cursor. rewrite Bounds, Entry in Cursor.
  specialize (Cursor repeat_byte_rows (repeat_byte_hint _ _ 54 Homes ltac:(lia))
    (proj2 repeat_byte_selected) w rt hs Layout Poll tick v).
  unfold measured_payload in Cursor. cbv zeta in Cursor.
  cbn [repeat_byte_input hint_name] in Cursor. rewrite Steps in Cursor.
  destruct (Cursor Seen) as (Address & Grant & l & At & Transfer).
  rewrite repeat_byte_line in At. injection At as <-.
  change (effective_address (mkAddress RAX 0) v =
    raw_address (proposed_address w repeat_byte_input) 3) in Address.
  assert (Home : proposed_address w repeat_byte_input = get_reg S64 RDX (initial w))
    by apply input_word.
  rewrite base_operand, Home in Address.
  unfold proposed_pointer in Grant. rewrite base_operand, Home in Grant.
  pose proof (proj1 (repeat_byte_displaced _ _ _ _ _ _ Layout Poll (or_intror eq_refl) Seen))
    as Flight.
  split; [exact (repeat_byte_live _ _ _ _ 55 _ Layout Poll ltac:(lia) Seen)|].
  split; [exact Flight|]. split; [now rewrite Address, Flight|]. exact (conj Grant Transfer).
Qed.

(** The store needs a write grant. Each word load
    needs a new read grant. We check both claims against
    the table at the point where they become available. *)
Definition repeat_byte_span pc need :=
  match nth_error repeat_byte_table pc with
  | Some (Some k) =>
      knows (claims (learn repeat_byte_bounds repeat_byte_code pc repeat_byte_context k))
        (Span RCX (Origin RDX 0) 8 need 1)
  | _ => false
  end.

Theorem repeat_byte_grant w rt hs tick pc v need :
  well_placed repeat_byte_bounds w -> poll_contract repeat_byte_bounds w rt ->
  arrives rt hs repeat_byte_entry repeat_byte_code (initial w) tick pc v ->
  ((pc = 39%nat /\ need = Write) \/ (pc = 52%nat /\ need = Read)) ->
  access_res (objects w) (get_reg S64 RDX (initial w)) (authority w RCX) 8 need 1 = Some ok.
Proof.
  intros Layout Poll Seen Pc.
  assert (Span : repeat_byte_span pc need = true)
    by (destruct Pc as [[-> ->]|[-> ->]]; vm_compute; reflexivity).
  destruct (repeat_byte_rows _ _ _ Layout Poll _ _ _ Seen) as (k & At & Valid).
  unfold repeat_byte_span in Span. rewrite At in Span. apply knows_spec in Span.
  destruct (learn_sound _ _ _ _ _ _ _ _ _ repeat_byte_context _ Layout Seen Valid)
    as (_ & _ & _ & Claims).
  rewrite Forall_forall in Claims. destruct (Claims _ Span) as (_ & _ & _ & _ & Pass).
  rewrite input_word in Pass. exact Pass.
Qed.
