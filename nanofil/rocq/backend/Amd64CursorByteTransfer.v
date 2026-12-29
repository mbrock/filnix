(** Which pointer did the byte load use? We recover
    its two input words and the caller's [[capability]]
    at every visit. The address, displacement and saved
    [[lower]] word all come from the compiled function. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Frame Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeTransfer Amd64StaticUsesLines
  Amd64StaticUsesMap Amd64AuditSpans Amd64AuditWorld Amd64AuditClaims Amd64AuditCheck
  Amd64AuditInterface Amd64Location Amd64LocationChoice Amd64LocationAgreement
  Amd64LocationSetup Amd64CursorPermission Amd64CursorTransfer Amd64CursorLocation
  Checks Compile Amd64Compiled Amd64AuditSafety Amd64ByteFamily Amd64ByteCertificate
  Amd64ByteSource Amd64CursorByte.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The input pointer and its saved words

    The caller passes the address in [%rdx] and the lower
    word in [%rcx]. We check where the compiler puts each
    word. The table must record the original eight-byte
    write check at the start of the address calculation. *)

Definition argument_hint loc root :=
  LocationHint (TAtom "p") 0 (TAtom "p") 0
    (PointerClaim loc root RDX 0 RCX).

Definition register_hint := argument_hint (PmReg HR10) 32.

Definition hint_summary sy f table first h :=
  match lower_function sy f with
  | Some pl =>
      match allocated_context sy f pl with
      | Some rc =>
          let spec := from_plan pl (rc_cx rc) in
          Some (bounds spec, symbol spec, check_hint f pl rc table first h,
                claims_at table first h word_fact [])
      | None => None
      end
  | None => None
  end.

Lemma register_hint_checked n form d :
  0 <= d < 8 ->
  hint_summary (byte_sy n d) (byte_function n d) (byte_certificate form d)
    (byte_first form) register_hint = Some (byte_bounds,byte_entry,true,true).
Proof.
  intro Range. destruct form as [i|i]; each_byte d Range; vm_compute; reflexivity.
Qed.

(** ## The address and lower word at each visit

    The count of executed instructions distinguishes
    repeated visits. We use the setup on the same visit
    to recover the pointer's two words. The resulting
    permission names the caller's actual root in [%rcx]. *)

Definition caller_byte a entry code first steps loc root d :=
  forall w rt hs, well_placed a w -> poll_contract a w rt ->
  forall tick v,
    let pc := (first + steps)%nat in
    let addr := mkAddress RAX 0 in
    let p := effective_address addr v in
    let input := get_reg S64 RDX (initial w) in
    let base := get_reg S64 RCX (initial w) in
    arrives rt hs entry code (initial w) tick pc v ->
    (steps <= tick)%nat /\
    exists u, arrives rt hs entry code (initial w) (tick-steps) first u /\
      location_word u loc = input /\
      read_at S64 (bytes u) (get_reg S64 RBP u - root) = base /\
      inside_frame a w u loc /\ inside_frame a w u (PmSlot root) /\
      disjoint_locations loc root /\
      p = raw_address input d /\
      cursor_grant (objects w) (mkPtr input (authority w RCX)) (root_id w RCX) p
        (XLoad (LdNarrow Ub)) Read /\
      exists l, nth_error code pc = Some l /\
        cursor_payload a w rt (hs tick pc) l v RCX S8 addr Read 1.

Theorem byte_with_hint sy f pl em code first steps d a entry table loc root :
  lower_function sy f = Some pl -> setjmp_func f = false ->
  cursor_emitter sy f pl = Some em ->
  byte_steps em d = steps -> byte_visits code first em d ->
  hint_summary sy f table first (argument_hint loc root) = Some (a,entry,true,true) ->
  location_table a code entry table ->
  caller_byte a entry code first steps loc root d.
Proof.
  intros Lower Ordinary Context <- Visits Hint Rows.
  unfold cursor_emitter in Context. rewrite Ordinary in Context.
  unfold hint_summary in Hint. rewrite Lower in Hint.
  destruct (allocated_context sy f pl) as [rc|] eqn:Allocated; [|discriminate].
  injection Context as <-. injection Hint as <- <- Checked Claims.
  intros w rt hs Layout Poll tick v pc addr p input base Seen.
  pose proof (Visits _ _ _ _ _ _ Seen) as Visit.
  destruct (measured_visit sy f pl rc code table first (argument_hint loc root)
    word_fact [] (byte_choice d) (XLoad (LdNarrow Ub)) d Read S8
    Lower Rows Checked Claims eq_refl w rt hs Layout Poll tick v Visit)
    as (Address & Grant & Line).
  destruct Visit as (Count & u & word & l & Before & _).
  destruct (checked_measurements _ _ _ _ _ _ _ _ Lower Rows Checked
    w rt hs Layout Poll _ _ Before) as (_ & _ & Actual & _).
  assert (Proposed : proposed_address w (argument_hint loc root) = input).
  { apply input_word. }
  split; [exact Count|]. exists u. split; [exact Before|].
  split; [rewrite <- Proposed; exact (location_address _ _ _ _ Actual)|].
  split; [exact (location_lower _ _ _ _ Actual)|].
  split; [exact (address_inside _ _ _ _ Actual)|].
  split; [exact (lower_inside _ _ _ _ Actual)|].
  split; [exact (location_separate _ _ _ _ Actual)|].
  rewrite <- Proposed. exact (conj Address (conj Grant Line)).
Qed.

(** ## Every literal and byte displacement

    We verify the control flow table for the chosen
    form of the store. A separate calculation locates
    its load, whose address always comes from [%r10].
    The caller need only supply the ordinary inputs. *)

Theorem byte_caller_transfer n d :
  0 <= d < 8 ->
  caller_byte byte_bounds byte_entry (byte_code n d)
    (byte_first (choose_store n)) 1 (PmReg HR10) 32 d.
Proof.
  intro Range.
  destruct (byte_family_cursor n d Range) as
    (pl & em & Lower & _ & Context & _ & _ & _ & Steps & _ & Visits).
  eapply (byte_with_hint (byte_sy n d) (byte_function n d) pl em
    _ _ _ _ _ _ (byte_certificate (choose_store n) d)).
  - exact Lower.
  - reflexivity.
  - exact Context.
  - exact Steps.
  - exact Visits.
  - exact (register_hint_checked n _ d Range).
  - exact (abi_location_table _ _ _ _ _
      (byte_checked _ d (store_fits n) Range)).
Qed.

(** The starting IR has no explicit checks. We force
    the pieces produced by the ordinary compiler and
    recover both the general safety result and this
    particular pointer's two words at the load. *)
Theorem byte_source_cursor n d :
  0 <= d < 8 ->
  exists ps spec,
    compile_allocated_checks CMCombined (byte_source n d) = Pieces ps /\
    force_pieces ps = Some [[byte_code n d]; []; [EmitModule.end_lines]] /\
    final_module CMCombined (byte_source n d) = Some (byte_ir n d) /\
    valid (byte_ir n d) = Some true /\
    cursor_witness (byte_ir n d) (byte_function n d) (byte_next d) 1 = Some (word_fact,[]) /\
    byte_interface n d = Some spec /\
    safe_entry (byte_sy n d) (byte_function n d) spec (byte_code n d) /\
    caller_byte byte_bounds byte_entry (byte_code n d)
      (byte_first (choose_store n)) 1 (PmReg HR10) 32 d.
Proof.
  intro Range.
  destruct (byte_source_safe n d Range)
    as (ps & spec & Compile & Output & Final & Valid & Interface & Safe).
  exists ps,spec.
  exact (conj Compile (conj Output (conj Final (conj Valid (conj (byte_witness n d Range)
    (conj Interface (conj Safe (byte_caller_transfer n d Range)))))))).
Qed.
