(** We prove that the two procedures pass the additional
    checks for returning a stored word. The caller changes
    position when the setter needs an extra instruction.
    We account for that shift in both the call site and the
    exception handler. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64AuditCompiler
  Amd64AuditOptimized Amd64FipChecked Amd64Word Amd64Machine
  Amd64Step Amd64Asm Amd64AuditWorld Amd64AuditState Amd64AuditDecode
  Amd64AuditInterface Amd64ByteFamily Amd64ByteCertificate
  Amd64FipStack Amd64FipCheck Amd64FipModel Amd64FipProfiles Amd64FipNested
  Amd64FipPairs Amd64FipEndpoint Amd64FipRegion Amd64FipStoreExit Amd64FipStoreCall
  Amd64FipStoreRead Amd64FipStoreResult Amd64FipStoreTrace Amd64FipStoreCases
  Amd64FipLiteral Amd64FipLiteralTable.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The return from the setter

    The only instruction that depends on the literal
    cannot be a return. We check the other rows for a
    single return position and prove the condition there. *)

Definition other_endpoints {A : Type} ls (tab : list (option A)) hole last :=
  forallb (fun pc => Nat.eqb pc hole || endpoint_at ls tab (fun j _ => Nat.eqb j last) pc)
    (seq 0 (List.length tab)).

Lemma check_single_endpoint {A : Type} ls (tab : list (option A)) test hole op last :
  local_opcode ls hole = Some op -> op <> Return ->
  other_endpoints ls tab hole last = true ->
  (forall k, test last k = true) ->
  check_endpoints ls tab test = true.
Proof.
  intros Local Different. unfold other_endpoints, check_endpoints. rewrite !forallb_forall.
  intros Other Test pc Range. specialize (Other pc Range).
  unfold endpoint_at in *. destruct (nth_error tab pc) as [[k|]|]; try reflexivity.
  apply orb_true_iff in Other as [At|Check].
  - apply Nat.eqb_eq in At. subst pc.
    destruct (local_opcode_line _ _ _ Local) as (name & suffix & args & Here & _ & Decode).
    rewrite Here, Decode. destruct op; congruence.
  - destruct (nth_error ls pc) as [l|]; [|reflexivity].
    destruct (audit_decode l) as [action|]; [|reflexivity].
    destruct action; try reflexivity. apply Nat.eqb_eq in Check. rewrite Check. apply Test.
Qed.

Definition literal_value form := match form with ShortStore i | WideStore i => i end.
Definition literal_pc form := match form with ShortStore _ => 27%nat | WideStore _ => 28%nat end.

Lemma literal_opcode form :
  fits_store form = true ->
  local_opcode (body_lines (literal_file form)) 27 = Some (store_opcode form).
Proof.
  intro Fits. unfold local_opcode.
  assert (At : nth_error (body_lines (literal_file form)) 27 = hd_error (store_lines form))
    by (destruct form; vm_compute; reflexivity).
  rewrite At. destruct (store_decode _ Fits) as (name & suffix & args & Here & Decode).
  rewrite Here. assert (Direct : direct_target (Ins name suffix args) = None).
  { destruct form; injection Here as <- <- <-; reflexivity. }
  now rewrite Direct.
Qed.

Lemma literal_assignment form :
  fits_store form = true ->
  puts_literal (body_lines (literal_file form)) (literal_pc form) (literal_value form) = true.
Proof.
  intro Fits. pose proof (literal_opcode _ Fits) as Here.
  destruct form as [i|i]; cbn [literal_pc literal_value]; unfold puts_literal.
  - rewrite Here. cbn [store_opcode]. rewrite (Z.eqb_refl i). reflexivity.
  - assert (Store : local_opcode (body_lines (literal_file (WideStore i))) 28 =
          Some (Ordinary (IStore S64 RDX (mkAddress RAX 0)))) by (vm_compute; reflexivity).
    rewrite Store. cbn [loads_literal]. rewrite Here. cbn [store_opcode]. rewrite (Z.eqb_refl i). reflexivity.
Qed.

Theorem literal_summary form :
  fits_store form = true ->
  check_store_exit 4 (literal_file form) setter_profile 0 (literal_value form) = true.
Proof.
  intro Fits. unfold check_store_exit. cbv zeta. rewrite literal_table_exact by exact Fits.
  apply (check_single_endpoint _ _ _ _ _ (S (S (S (literal_pc form)))) (literal_opcode _ Fits)).
  - destruct form; discriminate.
  - destruct form; vm_compute; reflexivity.
  - intro k. unfold store_exit_at. rewrite (literal_assignment _ Fits).
    destruct form; vm_compute; reflexivity.
Qed.

(** ## The call and the reload

    We move the boundary of the caller's exception path
    by the length of the extra move. This adjustment lets
    us use the same return certificate for both cases. *)

Definition literal_shift form := match form with ShortStore _ => 0%nat | WideStore _ => 1%nat end.
Definition literal_call form := (161 + literal_shift form)%nat.
Definition literal_region form pc := read_region (pc - literal_shift form)%nat.

Lemma literal_invocation form :
  fits_store form = true ->
  calls_setter 4 (literal_file form) (literal_call form) setter_profile 0 (literal_value form).
Proof.
  intros Fits. split; [destruct form; vm_compute; reflexivity|].
  split; [reflexivity|exact (literal_summary _ Fits)].
Qed.

Lemma literal_reload form :
  fits_store form = true ->
  returns_word 4 (literal_file form) reader_profile (literal_region form)
    (literal_call form) 13 6 0 R10 = true.
Proof.
  intro Fits. unfold returns_word, reads_setter, forwards_rdx, reload_at, one_return, check_region.
  rewrite !literal_table_exact by exact Fits.
  destruct form; vm_compute; reflexivity.
Qed.

(** ## What the source integer means

    The assembler sees a signed representative for the low
    64 bits of the source literal. Both ways to materialize
    that representative lead to the same register result. *)

Lemma literal_bits n :
  wrap S64 (literal_value (choose_store n)) = wrap S64 n.
Proof.
  unfold choose_store, integer_immediate. fold (signed_literal n).
  assert (Signed : signed_literal n = signed_at S64 n).
  { unfold signed_literal. rewrite Z.geb_leb. reflexivity. }
  destruct ((-two31 <=? signed_literal n) && (signed_literal n <=? two31 - 1));
    cbn [literal_value]; rewrite Signed; apply wrap_signed_at.
Qed.

Lemma literal_reader_spec n :
  function_interface (literal_sy n) reader = Some (inputs reader_profile).
Proof. vm_compute. reflexivity. Qed.

Lemma literal_selection form :
  select_profile (literal_file form) (profile_name reader_profile) = Some reader_profile /\
  profile_bounds reader_profile = CallBounds 72 [RCX] /\
  profile_name reader_profile = read_after_name.
Proof. vm_compute. repeat split. Qed.

Theorem literal_round_trip n md outputs file area height rt link w target t :
  rooted_compile false 4 72 CMCombined (literal_source n) = Some (md,outputs,file) ->
  stride area = 72 -> rooted_stack area (CallBounds 72 [RCX]) (S height) w ->
  stack_poll area w rt ->
  execution (image file) rt link (S height) read_after_name (initial w) target t ->
  get_reg S64 RDX t = wrap S64 n /\
  access_res (objects w) (get_reg S64 RDX (initial w)) (authority w RCX) 8 Write 1 = Some ok /\
  paired_result (module_symbols md) reader area file rt link height reader_profile w
    (literal_call (choose_store n)) 13 setter_profile 0 (literal_value (choose_store n)) R10 target t.
Proof.
  rewrite literal_compile. intro Build. injection Build as <- <- <-.
  intros Stride Layout Poll Done.
  remember (choose_store n) as form eqn:Form.
  assert (Fits : fits_store form = true) by (rewrite Form; apply store_fits).
  destruct (literal_selection form) as (Selected & Bounds & Name).
  assert (Active : activation 4 area height (literal_file form) rt reader_profile w).
  { constructor.
    - rewrite Stride. exact (literal_checked _ Fits).
    - exact (proj1 (profile_found _ _ _ Selected)).
    - now rewrite Bounds.
    - exact Poll. }
  rewrite <- Name in Done.
  pose proof (paired_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (literal_reader_spec n) Active Selected (literal_invocation _ Fits) (literal_reload _ Fits) Done)
    as Result.
  split.
  - rewrite (proj1 (proj2 Result)), Form. apply literal_bits.
  - split; [|exact Result]. destruct Result as (_ & _ & WriteOk & _).
    rewrite Bounds in WriteOk. exact (input_write _ _ _ WriteOk).
Qed.
