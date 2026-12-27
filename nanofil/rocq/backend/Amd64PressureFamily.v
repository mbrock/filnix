(** We ask the compiler to store any integer and
    return any byte of the stored word. Seven live
    integers compete with the pointer for registers.
    Both words of the pointer spill to the stack.

    The integer and byte offset stay symbolic in the
    source. The compiler decides whether a single
    instruction can store the integer and whether
    it needs to add an offset before the load. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile Amd64Compiled
  PizlonateEvidenceProof Amd64Word Amd64Machine Amd64Asm Amd64AuditWorld
  Amd64AuditInterface Amd64LocationPressure Amd64LocationSpills Amd64ByteFamily.
From Backend Require PizlonateProof.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The source and its checked form

    The store ends the first block. The second block
    adds the displacement to the pointer, loads a byte,
    then uses the seven integers before returning. *)

Definition spilled_source n d :=
  PizlonateProof.enc_umodule [UIFunc
    (mkUFunc (TAtom "read_byte") (TAtom "export") (RClass W) [(P,TAtom "p")]
      [mkUBlock (TAtom "entry") []
        (map UCore seven_values ++ [UStore Wl (Const n) (Tmp (TAtom "p"))])
        ir{ goto "next" };
       mkUBlock (TAtom "next") []
        ([UCore ir{ %"h" : P = Add %"p", #d };
          ULoad (TAtom "y") W (LdNarrow Ub) (Tmp (TAtom "h"))] ++ map UCore seven_uses)
        ir{ ret %"y" }])].

Definition spilled_function n d :=
  ir_fn{ "export" "read_byte"(P %"p") -> (RClass W) {
    @"entry":
      code (seven_values ++ ir[
        %"chk0" : A = (Check 0 8 Write 1) %"p";
        store Wl [%"chk0" + 0] <- #n ]) => goto "next";
    @"next":
      code (ir[
        %"h" = %"p" +p #d;
        %"y" : W = (RawLoad (LdNarrow Ub) d) %"chk0" ] ++ seven_uses) => ret %"y"
  } }.

Definition spilled_ir n d := [IFunc (spilled_function n d)].
Definition spilled_sy n d := module_symbols (spilled_ir n d).
Definition spilled_lower n d :=
  item_code_allocated (spilled_sy n d) (IFunc (spilled_function n d)).
Definition spilled_interface n d :=
  function_interface (spilled_sy n d) (spilled_function n d).

Example original_pressure :
  spilled_source 305419896 3 = pressure_source /\
  spilled_function 305419896 3 = pressure_byte.
Proof. now split. Qed.

Lemma spilled_final n d :
  0 <= d < 8 -> final_module CMCombined (spilled_source n d) = Some (spilled_ir n d).
Proof. intro Range. each_byte d Range; vm_compute; reflexivity. Qed.

Lemma spilled_pieces n d :
  0 <= d < 8 ->
  compile_allocated_checks CMCombined (spilled_source n d) =
    Pieces (module_code_allocated (spilled_ir n d)).
Proof.
  intro Range.
  change (promoted_code CMCombined module_code_allocated (spilled_source n d) =
    Pieces (module_code_allocated (spilled_ir n d))).
  generalize module_code_allocated. intro emit.
  each_byte d Range; vm_compute; reflexivity.
Qed.

Lemma spilled_valid n d :
  0 <= d < 8 -> valid (spilled_ir n d) = Some true.
Proof.
  intro Range.
  destruct (allocated_valid _ _ _ (allocated_entry _ _ _ (spilled_pieces n d Range)))
    as (md & Final & Valid & _).
  rewrite (spilled_final _ _ Range) in Final. now injection Final as ->.
Qed.

Lemma spilled_caller n d :
  0 <= d < 8 ->
  option_map (fun spec => (bounds spec, symbol spec)) (spilled_interface n d)
    = Some (pressure_bounds,byte_entry).
Proof. intro Range. each_byte d Range; vm_compute; reflexivity. Qed.

(** ## The two blocks after lowering

    All members have the same frame and calling
    convention. We compute lowering at each permitted
    byte to isolate the only two changing operands.
    The proof keeps both operands symbolic during
    register allocation. *)

Definition spilled_blocks n d :=
  let p := AtValue (Tmp (TAtom "p")) in
  let plain := fun i => PInst (FPlain i) in
  [mkPBlock (TAtom "entry") [] (map plain seven_values ++
      [PInst (FFused (Check 0 8 Write 1) (AStore Wl 0 (Const n) p))])
      (PJump ir{ goto "next" });
   mkPBlock (TAtom "next") []
     ([plain ir{ %"h" = %"p" +p #d };
       PInst (FReused (ALoad (TAtom "y") W (LdNarrow Ub) d p))] ++ map plain seven_uses)
     (PReturnValue (RClass W) (Tmp (TAtom "y")) Registers)].

Definition with_blocks bs pl :=
  mkPlan (pl_name pl) (pl_linkage pl) (pl_ret pl) (pl_sig pl)
    (pl_frame pl) (pl_return pl) (pl_incoming pl) (pl_payload pl) bs
    (pl_object pl) (pl_nlocals pl) (pl_sites pl).

Lemma spilled_plan n d :
  0 <= d < 8 ->
  lower_function (spilled_sy n d) (spilled_function n d) =
    option_map (with_blocks (spilled_blocks n d)) (lower_function pressure_symbols pressure_byte).
Proof. intro Range. each_byte d Range; vm_compute; reflexivity. Qed.

(** ## The emitted instructions

    We keep the original compiler output around
    the store and the two uses of the offset.
    The second addition disappears at offset zero.
    The store needs an extra move for a wide literal. *)

Definition spilled_template form d :=
  let add := ins "add" "q" [imm d;reg "rax"] in
  firstn 40 pressure_code ++ store_lines form ++
  firstn 2 (skipn 41 pressure_code) ++ [add] ++
  firstn 2 (skipn 44 pressure_code) ++
  (if d =? 0 then [] else [add]) ++ skipn 47 pressure_code.

Definition spilled_code n d := spilled_template (choose_store n) d.

Lemma spilled_immediate d :
  0 <= d < 8 -> integer_immediate false d = Some d.
Proof. intro Range. each_byte d Range; vm_compute; reflexivity. Qed.

Theorem spilled_emission n d :
  0 <= d < 8 -> spilled_lower n d = Some (spilled_code n d).
Proof.
  intro Range. unfold spilled_code, spilled_lower, item_code_allocated. cbn beta iota.
  rewrite (spilled_plan n d Range).
  lazy -[integer_immediate load_const_reg choose_store spilled_template
        spilled_sy lines_reach_safepoint rentry_lines rexc_exit_lines
        rcheck_fail_block not_function_block runreachable_block
        EmitObject.function_object_lines origins unreachable_message
        ins]; unfold choose_store;
    rewrite (spilled_immediate d Range);
    destruct (integer_immediate false n) as [v|] eqn:Imm;
    [|rewrite (materialize_wide n Imm); generalize (signed_literal n); intro i];
    destruct d; vm_compute; reflexivity.
Qed.

Theorem spilled_module_emission n d :
  0 <= d < 8 ->
  force_pieces (module_code_allocated (spilled_ir n d)) =
  Some [[spilled_code n d]; []; [EmitModule.end_lines]].
Proof.
  intro Range. cbn [force_pieces module_code_allocated spilled_ir all_some map app].
  unfold item_piece_allocated. fold (spilled_sy n d). fold (spilled_lower n d).
  rewrite (spilled_emission n d Range). reflexivity.
Qed.
