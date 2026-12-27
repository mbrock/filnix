(** Pointer arithmetic changes the address and keeps the lower
    bound of the original pointer. Subtraction can turn into an
    addition with a negative displacement. We prove that the
    selected instructions compute the same word as the IR, even
    when only one sign of the offset fits an immediate. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require RegsProof.
From Backend Require Import Text Asm Plan Layout EmitInst Emit Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Asm Amd64Frame Amd64Checks Amd64Access Amd64Flow
  Amd64IR Amd64AllocatedHome Amd64AllocatedCheck Amd64AllocatedReload
  Amd64FlightAdd Amd64FlightIndex.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The address in the IR

    These three [[flight]] forms project an address and take
    the [[lower]] bound from the same pointer. Copy has no
    offset operand. We treat its displacement as zero. *)

Inductive flight_form :=
| AddOffset (v : value)
| SubOffset (v : value)
| CopyPointer.

Definition form_op form :=
  match form with AddOffset _ => Add | SubOffset _ => Sub | CopyPointer => Copy end.

Definition form_args p form :=
  match form with
  | AddOffset v | SubOffset v => offset_args p v
  | CopyPointer => [FAddress (Tmp p)]
  end.

Definition form_offset form :=
  match form with AddOffset v | SubOffset v => v | CopyPointer => Const 0 end.

Definition form_delta form (delta : Z) :=
  match form with AddOffset _ => delta | SubOffset _ => -delta | CopyPointer => 0 end.

Definition form_flight p d form := Flight d (form_op form) (form_args p form) (LowerOf (Tmp p)).

Definition form_sign form := match form with SubOffset _ => -1 | _ => 1 end.

(** The [[validator]] recognizes exactly these shapes when it
    follows a pointer back to the temporary that donated its
    lower bound. *)
Lemma flight_term_form p o args v sign :
  Validate.flight_term o args (Tmp p) = Some (v,sign) <->
  exists form, o = form_op form /\ args = form_args p form /\
    v = form_offset form /\ sign = form_sign form.
Proof.
  split.
  - unfold Validate.flight_term. intro Test.
    destruct o; try discriminate;
      destruct args as [|[|b] [|[x|] [|? ?]]]; try discriminate;
      destruct b as [r| |]; try discriminate;
      cbn [Validate.value_eqb] in Test;
      destruct (name_eqb r p) eqn:Same; try discriminate;
      apply term_eqb_eq in Same; subst r; injection Test as <- <-.
    all: first [exists CopyPointer; repeat split; reflexivity
               |exists (AddOffset x); repeat split; reflexivity
               |exists (SubOffset x); repeat split; reflexivity].
  - intros [[] [-> [-> [-> ->]]]];
      cbn [form_op form_args form_offset form_sign offset_args Validate.flight_term
           Validate.value_eqb]; unfold name_eqb; now rewrite term_eqb_refl.
Qed.

Lemma form_step ge cfg b rest j e m p d form delta a c :
  let addr := raw_address a (form_delta form delta) in
  lookup p e = Some (WPtr (mkPtr a c)) -> offset_value e (form_offset form) delta ->
  Semantics.step ge (at_code cfg b (form_flight p d form :: rest) j e m) =
    Semantics.Next (at_code cfg b rest j (put d (WPtr (mkPtr addr c)) e) m).
Proof.
  intros addr Ptr Index. unfold addr. destruct form as [v|v|].
  - exact (offset_step _ _ _ _ _ _ _ _ _ _ _ _ _ Ptr Index).
  - assert (Diff : wrap S64 (wrap S64 a - wrap S64 delta) = raw_address a (-delta)).
    { rewrite wrap_sub_l, wrap_sub_r. reflexivity. }
    cbn [Semantics.step at_code c_frame c_mem fr_at fr_doomed inst_step form_flight form_op
         form_args form_delta offset_args map_option flight_arg_x value_x flight_cap fr_env].
    rewrite Ptr, <- Diff. destruct v as [idx|z|]; cbn [offset_value form_offset] in Index.
    + cbn [value_x]. now rewrite Index.
    + now subst z.
    + contradiction.
  - cbn [Semantics.step at_code c_frame c_mem fr_at fr_doomed inst_step form_flight form_op
         form_args form_delta map_option flight_arg_x value_x flight_cap fr_env].
    rewrite Ptr. unfold raw_address. rewrite Z.add_0_r. reflexivity.
Qed.

(** ## Immediate subtraction

    The displacement field of [lea] can hold [-2^31] but
    cannot hold [2^31]. When the negated offset is too large,
    the emitter can still subtract the original immediate.
    A wider offset goes through the count register. *)

Local Lemma sub_after_move rt hs rc s p a delta :
  let cx := rc_cx rc in
  let move := rload_into rc (Tmp p) false "rax" "eax" in
  let minus := match integer_immediate false delta with
               | Some iv => [ins "sub" "q" [imm iv; reg "rax"]]
               | None => rload rc (Const delta) L "c" ++ [ins "sub" "q" [reg "rcx"; reg "rax"]]
               end in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s -> allocated_word rc s p a ->
  exists t, run_flow rt hs (move ++ minus) s = Some (None,t,[]) /\
    get_reg S64 RAX t = raw_address a (-delta) /\ bytes t = bytes s /\ scratch_only s t.
Proof.
  intros cx move minus L E F Ptr.
  set (u := set_reg S64 RAX a s).
  assert (Load : run_check hs move s = Some (None,u)).
  { unfold move. rewrite accumulator_move. now apply allocated_address_load. }
  assert (A : get_reg S64 RAX u = a).
  { unfold u. rewrite get_set_reg_same by reflexivity.
    apply wrap_small. exact (allocated_word_range _ _ _ _ Ptr). }
  unfold minus. destruct (integer_immediate false delta) as [iv|] eqn:Select.
  - assert (Fits : fits_signed S32 iv = true).
    { unfold integer_immediate in Select.
      destruct ((_ <=? _) && (_ <=? _)) eqn:Bound; [|discriminate].
      apply fits_signed_iff. change (- two31 <= iv < two31).
      injection Select as <-. rewrite andb_true_iff, !Z.leb_le in Bound. lia. }
    assert (D : decode_line (ins "sub" "q" [imm iv; reg "rax"]) =
                Some (IBinary BSub S64 (SImm iv) RAX)).
    { change (match (if fits_signed S32 iv then Some (SImm iv) else None) with
               | Some src => Some (IBinary BSub S64 src RAX) | None => None end =
              Some (IBinary BSub S64 (SImm iv) RAX)).
      now rewrite Fits. }
    eexists. split.
    + apply checked_flow. rewrite run_check_app, Load. cbn [run_check check_step ins].
      rewrite D. reflexivity.
    + cbn [step binary_value binary_writes source_value].
      rewrite get_reg_set_flags, get_set_reg_same by reflexivity.
      assert (Word : wrap S64 iv = wrap S64 delta)
        by exact (RegsProof.imm32_congruent _ _ _ Select).
      rewrite A, Word, wrap_wrap, wrap_sub_r. repeat split.
      intros. unfold u. now rewrite regs_set_flags, !regs_set_reg_other.
  - set (v := set_reg S64 RCX (wrap S64 delta) u).
    assert (Count : run_check (advance hs move) (rload rc (Const delta) Syntax.L "c") u =
                      Some (None,v)) by (apply allocated_constant_address; reflexivity).
    eexists. split.
    + apply checked_flow. unfold advance in Count.
      rewrite run_check_app, Load, run_check_app, Count. reflexivity.
    + cbn [step binary_value binary_writes source_value].
      rewrite get_reg_set_flags, get_set_reg_same by reflexivity. unfold v.
      rewrite get_set_reg_other by discriminate. rewrite get_set_reg_same by reflexivity.
      rewrite A, !wrap_wrap, wrap_sub_r. repeat split.
      intros. unfold u. now rewrite regs_set_flags, !regs_set_reg_other.
Qed.

(** With the source in a register, a representable negated
    displacement selects exactly the code for addition of
    that displacement. This also covers a zero displacement. *)
Local Lemma sub_constant rt hs rc s p a delta :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s -> allocated_word rc s p a ->
  exists t, run_flow rt hs
      (rflight_addr_into rc Sub (offset_args p (Const delta)) None "rax") s =
    Some (None,t,[]) /\ get_reg S64 RAX t = raw_address a (-delta) /\
    bytes t = bytes s /\ scratch_only s t.
Proof.
  intros cx L E F Ptr.
  pose proof (flight_add_address rt hs rc s p a (-delta) L E F Ptr) as Add.
  pose proof (sub_after_move rt hs rc s p a delta L E F Ptr) as Move.
  cbn [rflight_addr_into offset_args flight_add_args flight_arg_val rsub_into radd_into]
    in Add |- *.
  destruct (nm_find p (rc_reg rc)) as [r|].
  - assert (Free : String.eqb (hreg64 r) "rax" = false) by (destruct r; reflexivity).
    rewrite Free in Add |- *. destruct (integer_immediate false (-delta)); [exact Add|exact Move].
  - cbn [direct_src_operand]. destruct (integer_immediate false delta); exact Move.
Qed.

(** ## Dispatching the arithmetic

    Every form leaves the address in the accumulator and the
    pointer's root in its original slot. For a live index,
    subtraction takes the direct register or memory operand
    even when addition would use an indexed address. *)

Theorem flight_form_address rt hs rc s p a form delta :
  let cx := rc_cx rc in
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s ->
  allocated_word rc s p a -> offset_home rc s (form_offset form) delta ->
  exists t, run_flow rt hs
      (rflight_addr_into rc (form_op form) (form_args p form) None "rax") s =
      Some (None,t,[]) /\
    get_reg S64 RAX t = raw_address a (form_delta form delta) /\
    bytes t = bytes s /\ scratch_only s t.
Proof.
  intros cx L E F Ptr Index. destruct form as [v|v|].
  - exact (flight_offset_address _ _ _ _ _ _ _ _ L E F Ptr Index).
  - destruct v as [idx|z|]; cbn [form_offset offset_home] in Index.
    + exact (index_with_move true rt hs rc s p a idx delta L E F Ptr Index).
    + subst z. now apply sub_constant.
    + contradiction.
  - exists (set_reg S64 RAX a s). split.
    + cbn [rflight_addr_into form_op form_args flight_arg_val].
      rewrite accumulator_move. apply checked_flow. now apply allocated_address_load.
    + rewrite get_set_reg_same by reflexivity. split.
      * unfold raw_address. cbn [form_delta]. now rewrite Z.add_0_r.
      * repeat split. intros. now apply regs_set_reg_other.
Qed.

(** We can start with the actual operation and operands from
    the IR. When the validator finds an offset and a sign,
    the IR step and the emitted lines both use the signed
    displacement. Both keep the original lower bound available. *)
Corollary recognized_flight ge cfg b rest j e m p d o args v sign delta a c rt hs rc s :
  let cx := rc_cx rc in
  let addr := raw_address a (sign * delta) in
  Validate.flight_term o args (Tmp p) = Some (v,sign) ->
  lookup p e = Some (WPtr (mkPtr a c)) -> flight_offset rc s e v delta ->
  slots_laid_out cx -> frame_encodable cx -> frame_placed cx s -> allocated_word rc s p a ->
  Semantics.step ge (at_code cfg b (Flight d o args (LowerOf (Tmp p)) :: rest) j e m) =
    Semantics.Next (at_code cfg b rest j (put d (WPtr (mkPtr addr c)) e) m) /\
  exists t, run_flow rt hs (rflight_addr_into rc o args None "rax") s = Some (None,t,[]) /\
    get_reg S64 RAX t = addr /\ bytes t = bytes s /\ scratch_only s t.
Proof.
  intros cx addr Test Ptr [Value Index] L E F Word. unfold addr.
  apply flight_term_form in Test as [form [-> [-> [-> ->]]]].
  replace (form_sign form * delta) with (form_delta form delta).
  - split.
    + exact (form_step _ _ _ _ _ _ _ _ _ _ _ _ _ Ptr Value).
    + exact (flight_form_address _ _ _ _ _ _ _ _ L E F Word Index).
  - destruct form; cbn [form_sign form_delta form_offset offset_value] in *; lia.
Qed.
