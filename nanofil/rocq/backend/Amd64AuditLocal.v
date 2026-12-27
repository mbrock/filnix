(** A local object has two arrays inside the compiler's
    frame. One contains the payload. The other contains
    the [[lower]] word of each stored pointer. A load or
    store can use a scratch register to address either one.

    We start from the physical address that the instruction
    will use. We check its origin, its alignment and its
    entire width against the named slot in the selected
    frame. Padding grants no permission. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64LocalAccess Amd64LocalAccessLayout
  Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditFacts Amd64AuditClaims
  Amd64AuditDecode Amd64AuditEffect Amd64AuditRegisters Amd64AuditPermit
  Amd64AuditInterface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The caller and the failure handler

    The ABI aligns the stack before the caller pushes its
    return address. The compiler calls one handler to report
    a failed stack access and another for a reached unreachable
    instruction. If a handler returns, it must preserve the
    protected memory until the following trap. *)

Definition local_reporter := "filc_optimized_stack_access_check_fail".
Definition error_reporter := "filc_error".
Definition error_call := ins0 "call" [plt error_reporter].
Definition local_helpers := [poll_helper; local_reporter; error_reporter].

Definition handler_preserves a w rt name :=
  forall v t, call_helper rt name v = Some t -> preserves a w v t.

Definition reporter_contract a w rt :=
  sp w mod 16 = 8 /\ handler_preserves a w rt local_reporter /\
  handler_preserves a w rt error_reporter.

(** For a particular entry we can drop the extra requirement
    when the procedure contains no call to the error handler. *)
Definition reporters_for code a w rt :=
  sp w mod 16 = 8 /\ handler_preserves a w rt local_reporter /\
  (In error_call code -> handler_preserves a w rt error_reporter).

Lemma reporters_for_any code a w rt :
  reporter_contract a w rt -> reporters_for code a w rt.
Proof. intros (Aligned & Local & Error). exact (conj Aligned (conj Local (fun _ => Error))). Qed.

(** ## Identifying a local object

    A payload access uses [%rax]. A shadow access uses
    [%rdx] and must select one complete pointer word. The
    offsets in the frame layout count downwards from the
    saved frame pointer, eight bytes below the entry stack. *)

Definition local_base w obj area := sp w - 8 - local_depth obj area.

Definition granted_local cx w p n alignment :=
  exists id obj area offset,
    nm_find id (cx_locals cx) = Some obj /\
    local_bounds obj (cx_size cx) /\
    p = local_base w obj area + offset /\
    0 <= offset /\ 0 < n /\ offset + n <= ls_size obj /\
    0 < alignment /\ p mod alignment = 0 /\
    (area = LocalShadow -> n = 8 /\ offset mod 8 = 0).

Definition local_grant sy f a w p n alignment :=
  exists spec, function_interface sy f = Some spec /\ bounds spec = a /\
    granted_local (context spec) w p n alignment.

Definition local_names cx :=
  flat_map (fun bucket => map fst (snd bucket)) (ZMap.elements (cx_locals cx)).

Definition check_layout cx obj :=
  (0 <=? ls_size obj) && (ls_size obj <=? ls_padded obj) &&
  (ls_padded obj <=? ls_payload obj) && (ls_payload obj mod 16 =? 0) &&
  (ls_padded obj mod 16 =? 0) &&
  (ls_aux obj =? ls_payload obj + ls_padded obj + eight) && (ls_aux obj <=? cx_size cx).

Definition names_local cx area d n id :=
  match nm_find id (cx_locals cx) with
  | Some obj =>
      let offset := d + 8 + local_depth obj area in
      check_layout cx obj && (0 <=? offset) && (offset + n <=? ls_size obj) &&
      match area with
      | LocalPayload => true
      | LocalShadow => (n =? 8) && (offset mod 8 =? 0)
      end
  | None => false
  end.

Definition scratch_area addr :=
  match address_base addr with
  | RAX => Some LocalPayload
  | RDX => Some LocalShadow
  | _ => None
  end.

Definition local_origin a cx k addr n alignment : option Z :=
  match scratch_area addr, address_origin (words k) addr with
  | Some area, Some (Origin RSP d) =>
      if (-stack_depth a <=? d) && (0 <? n) && (d + n <=? -8) &&
         (0 <? alignment) && (16 mod alignment =? 0) && ((d + 8) mod alignment =? 0) &&
         existsb (names_local cx area d n) (local_names cx)
      then Some d else None
  | _, _ => None
  end.

Lemma check_layout_sound cx obj :
  check_layout cx obj = true -> local_bounds obj (cx_size cx).
Proof.
  unfold check_layout, local_bounds. rewrite !andb_true_iff, !Z.leb_le, !Z.eqb_eq. tauto.
Qed.

Lemma local_alignment w d alignment :
  sp w mod 16 = 8 -> 0 < alignment -> 16 mod alignment = 0 ->
  (d + 8) mod alignment = 0 -> (sp w + d) mod alignment = 0.
Proof.
  intros Stack Positive Base Offset.
  replace (sp w + d) with (16 * (sp w / 16) + (d + 8)) by
    (pose proof (Z.div_mod (sp w) 16 ltac:(lia)); lia).
  rewrite Z.add_mod, Z.mul_mod, Base, Offset by lia. now rewrite Z.mul_0_l, !Z.mod_0_l by lia.
Qed.

(** The input register and displacement determine the
    address without wrapping. We recover one slot by a
    full name lookup even when two names hash to the same
    bucket. *)
Theorem local_origin_sound a w cx k addr n alignment d v :
  well_placed a w -> sp w mod 16 = 8 -> holds_all a w k v ->
  local_origin a cx k addr n alignment = Some d ->
  effective_address addr v = sp w + d /\
  -stack_depth a <= d /\ d + n <= -8 /\
  exists area, scratch_area addr = Some area /\
    exists id obj offset, nm_find id (cx_locals cx) = Some obj /\
    local_bounds obj (cx_size cx) /\
    sp w + d = local_base w obj area + offset /\
    0 <= offset /\ 0 < n /\ offset + n <= ls_size obj /\
    0 < alignment /\ (sp w + d) mod alignment = 0 /\
    (area = LocalShadow -> n = 8 /\ offset mod 8 = 0).
Proof.
  intros Layout Stack (_ & Known & _) Test.
  unfold local_origin in Test.
  destruct (scratch_area addr) as [area|] eqn:Area; [|discriminate].
  destruct (address_origin (words k) addr) as [[r off]|] eqn:Base; [|discriminate].
  destruct r; try discriminate.
  destruct (_ && _) eqn:Accepted; [|discriminate].
  injection Test as ->.
  rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt, !Z.eqb_eq in Accepted.
  destruct Accepted as ((((((Lo & Size) & Hi) & Al) & Scale) & Div) & SomeSlot).
  split.
  { rewrite (address_origin_sound _ _ _ _ _ Known Base).
    change (wrap S64 (sp w + d) = sp w + d).
    apply wrap_small. pose proof (stack_extent _ _ Layout).
    pose proof (stack_top _ _ Layout). lia. }
  split; [exact Lo|]. split; [exact Hi|]. exists area. split; [reflexivity|].
  apply existsb_exists in SomeSlot as (id & _ & Found).
  unfold names_local in Found.
  destruct (nm_find id (cx_locals cx)) as [obj|] eqn:Slot; [|discriminate].
  cbv zeta in Found. rewrite !andb_true_iff, !Z.leb_le in Found.
  destruct Found as (((Bounds & Begin) & End) & Kind).
  exists id,obj,(d + 8 + local_depth obj area).
  split; [exact Slot|]. split; [exact (check_layout_sound _ _ Bounds)|].
  split; [unfold local_base; lia|]. split; [exact Begin|]. split; [exact Size|].
  split; [exact End|]. split; [exact Al|].
  split; [exact (local_alignment _ _ _ Stack Al Scale Div)|].
  intros ->. now rewrite andb_true_iff, !Z.eqb_eq in Kind.
Qed.
