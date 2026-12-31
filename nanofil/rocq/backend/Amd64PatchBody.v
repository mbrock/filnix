(** The patch body contains a single bounds check. Every
    later store uses a displacement from R10. A large
    integer can require an extra instruction to put the
    value in RDX, so even the length of the code depends
    on the values that the function writes. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse FrameSlots Abi Layout EmitInst Emit Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitSafety Amd64ByteFamily
  Amd64Patch Amd64PatchValid Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks
  Amd64PatchLive Amd64PatchAllocate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition patch_built :=
  build_rctx (patch_plan 8 0 []) (rev' patch_rev) patch_cm home_pointer.
Definition patch_cx := rc_cx patch_built.
Definition patch_rc sy framed :=
  mkRCtx patch_cx (rc_reg patch_built) (rc_class patch_built) (rc_saves patch_built) framed sy.

Lemma build_patch n x fs :
  build_rctx (patch_plan n x fs) (rev' patch_rev) patch_cm home_pointer = patch_built.
Proof. reflexivity. Qed.

(** ## The literal stores

    The byte and halfword forms truncate a literal to
    the operand width. The four-byte form chooses a signed
    representative. The eight-byte form uses the same
    choice of instruction as the byte reader. *)

Definition field_store sz v :=
  match sz with
  | ByteField => [ins "mov" "b" [imm (v mod 256); mem 0 "rax"]]
  | HalfField => [ins "mov" "w" [imm (v mod 65536); mem 0 "rax"]]
  | IntField => [ins "mov" "l" [imm ((v + two31) mod two32 - two31); mem 0 "rax"]]
  | LongField => store_lines (choose_store v)
  end.

Lemma literal_store rc sz v :
  rraw_store rc (field_width sz) (Const v) = field_store sz v.
Proof.
  destruct sz; try reflexivity.
  change (match integer_immediate false v with
          | Some i => [ins "mov" "q" [imm i; mem 0 "rax"]]
          | None => load_const_reg v false "rdx" "edx" ++
                      [ins "mov" "q" [reg "rdx"; mem 0 "rax"]]
          end = store_lines (choose_store v)).
  unfold choose_store. destruct (integer_immediate false v) eqn:Imm; [reflexivity|].
  rewrite materialize_wide by assumption. reflexivity.
Qed.

Definition field_lines f :=
  ins "lea" "q" [mem (field_off f) "r10"; reg "rax"]
  :: field_store (field_kind f) (field_value f).

Definition patch_kind n := mkKind n true 1.
Definition patch_setup :=
  [ins "mov" "q" [reg "r10"; reg "rax"]; ins "mov" "q" [mem (-24) "rbp"; reg "rcx"]].

Definition patch_initial n x :=
  patch_setup ++ access_check patch_cx (patch_kind n) ++ store_lines (choose_store x).

Lemma emit_field sy framed b i f :
  reinst_lines (patch_rc sy framed) b (EPlain i (PInst (field_reuse f))) = field_lines f.
Proof.
  unfold field_lines. rewrite <- (literal_store (patch_rc sy framed)). reflexivity.
Qed.

Lemma emit_first sy framed b i n x :
  reinst_lines (patch_rc sy framed) b (EPlain i (PInst (patch_check n x))) = patch_initial n x.
Proof.
  unfold patch_initial. change (store_lines (choose_store x)) with (field_store LongField x).
  rewrite <- (literal_store (patch_rc sy framed) LongField). reflexivity.
Qed.

(** ## The whole block

    We compose the instruction equations in the order
    that the emitter uses. It makes a trial pass with
    a linked frame, then checks whether the body can
    reach a safepoint. *)

Definition patch_return sy framed :=
  rejump_lines (patch_rc sy framed) (TAtom "entry") None (EJumpPlain (PReturnVoid Registers)).

Definition patch_body sy framed n x fs :=
  label (block_label patch_cx (TAtom "entry"))
  :: patch_initial n x ++ flat_map field_lines fs ++ patch_return sy framed.

Lemma field_list sy framed b i fs :
  flat_map (reinst_lines (patch_rc sy framed) b) (field_insts i fs) = flat_map field_lines fs.
Proof.
  revert i. induction fs as [|f fs IH]; intro i; [reflexivity|].
  cbn [field_insts flat_map]. now rewrite emit_field, IH.
Qed.

Lemma emit_patch_body sy framed n x fs :
  reblocks_lines_acc (patch_rc sy framed) (patch_eblocks n x fs) [] =
    patch_body sy framed n x fs.
Proof.
  unfold patch_eblocks. rewrite emitted_cons.
  change (reblocks_lines_acc (patch_rc sy framed) [] []) with (@nil line).
  rewrite app_nil_r. unfold emitted_block.
  cbn [eb_label eb_insts eb_jump]. rewrite Amd64Survives.instruction_lines.
  cbn [rev app patch_instructions flat_map]. rewrite emit_first, field_list.
  unfold patch_body. rewrite <- app_assoc. reflexivity.
Qed.

Lemma no_field_calls fs :
  lines_reach_safepoint (flat_map field_lines fs) = false.
Proof.
  unfold lines_reach_safepoint. induction fs as [|[sz d v] fs IH]; [reflexivity|].
  cbn [flat_map]. rewrite existsb_app, IH, orb_false_r.
  destruct sz; try reflexivity.
  unfold field_lines. cbn [field_kind field_value field_store]. now destruct (choose_store v).
Qed.

Lemma no_patch_calls sy framed n x fs :
  lines_reach_safepoint (patch_body sy framed n x fs) = false.
Proof.
  pose proof (no_field_calls fs) as Fields.
  unfold patch_body, patch_initial, lines_reach_safepoint in *.
  cbn [existsb]. rewrite !existsb_app, Fields.
  destruct (choose_store x), framed; reflexivity.
Qed.

Lemma patch_context sy n x fs :
  allocated_context sy (patch_function n x fs) (patch_plan n x fs) = Some (patch_rc sy false).
Proof.
  unfold allocated_context.
  rewrite patch_numbers, patch_params_body, patch_selected, patch_numbered.
  change (nm_find va_snapshot patch_tm) with (@None nat).
  change (names_to_tids patch_tm (map snd patch_params)) with [O].
  unfold function_registers. rewrite patch_no_setjmp. rewrite pointer_allocate. unfold entry_plan. rewrite patch_sharing, build_patch.
  fold patch_cx (patch_rc sy true). rewrite emit_patch_body, no_patch_calls. reflexivity.
Qed.
