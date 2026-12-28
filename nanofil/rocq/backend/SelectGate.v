(** The gate corpus contains a function that returns the constant two.
    It needs no temporary homes, but its prologue must still establish
    the frame that the return rule consumes. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditEffect Amd64AllocatedHome Amd64StaticUsesLines
  Amd64AuditInterface Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64Compiled
  Amd64File Located LocatedAllocation Gimso SelectHeap SelectRep SelectFile SelectFragment
  SelectLayout SelectCopy SelectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Module Source.
Import IRNotation.
Definition f := ir_fn{ "export" "f"() -> (RClass L) { @"start": => ret #2 } }.
End Source.
Import Source.
Definition md := [IFunc f].
Definition sy := Abi.module_symbols md.
Definition lo := allocated_layout sy.
Definition outputs := Eval vm_compute in
  match force_pieces (module_code_allocated md) with Some os => os | None => [] end.
Definition code := output_lines outputs.

Example validated : Validate.valid md = Some true.
Proof. vm_compute. reflexivity. Qed.

Example compiled : force_pieces (module_code_allocated md) = Some outputs.
Proof. vm_compute. reflexivity. Qed.

(** We compute the plan and its register assignment once. The listing
    theorem then ties this assignment to the complete assembly file. *)
Local Ltac extract_option term :=
  let value := eval vm_compute in term in
  lazymatch value with Some ?x => exact x end.
Definition pl : plan.
Proof. extract_option (Abi.lower_function sy f). Defined.
Definition rc : rctx.
Proof. extract_option (allocated_context sy f pl). Defined.
Definition spec : interface.
Proof. extract_option (function_interface sy f). Defined.

Lemma plan_ok : Abi.lower_function sy f = Some pl.
Proof. vm_compute. reflexivity. Qed.
Lemma context_ok : allocated_context sy f pl = Some rc.
Proof. vm_compute. reflexivity. Qed.
Lemma interface_ok : function_interface sy f = Some spec.
Proof. vm_compute. reflexivity. Qed.

Definition st : store := fun _ => CWord (WInt 0).
Definition entry m := mkLConfig (mkLFrame f st [] None (Enter (TAtom "start") None)) [] m (-1).
Definition returning m := at_inst f st [] (TAtom "start") [] (JRet (Const 2)) m (-2).
Definition lines := rejump_lines rc (TAtom "start") None
  (EJumpPlain (PReturnValue (RClass L) (Const 2) Plan.Registers)).

Definition first_block : block.
Proof. extract_option (nth_error (fn_blocks f) 0). Defined.
Definition emitted : eblock.
Proof. extract_option (nth_error (allocated_blocks pl) 0). Defined.

Lemma placed_return m : position outputs 0 f pl rc (lf_at (lc_frame (returning m))) 12 lines.
Proof.
  apply (executing outputs 0 f pl rc 0 first_block emitted [] [] eq_refl eq_refl).
  repeat split; constructor.
Qed.

Lemma enter ge m : lreachable ge lo (entry m) (returning m).
Proof.
  apply rt_step. eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=config_of lo (returning m)); try apply loses_same; try reflexivity.
  - apply step_next. reflexivity.
  - split; [|intros; reflexivity]. intros n k InTemps [Defined|Changed].
    + contradiction.
    + exfalso. apply Changed. reflexivity.
Qed.

Definition call w := mkFunctionCall "pizlonatedFIP2_f" f [] (objects w) (initial w).

(** The prologue writes just two words. The caller reserves both
    words outside the heap and below the saved return address. *)
Definition pushed w := write_at S64 (bytes (initial w)) (sp w - 8) (get_reg S64 RBP (initial w)).

Lemma established w u : caller (bounds spec) w ->
  bytes u = write_at S64 (pushed w) (sp w - 16) (thread w) -> mapped u = mapped (initial w) ->
  get_reg S64 RBP u = sp w - 8 -> stack u = sp w - 40 ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) u =
    get_reg S64 (home_register r) (initial w)) ->
  represents md (initial w) (returning (objects w)) u.
Proof.
  intros (Layout & Data & Room & Space & _) Bytes Map BP SP Rest.
  change (limit (initial w) < sp w - 56 + 16) in Room.
  change (forall x, (limit (initial w) - 16 <= x < sp w + 8 \/ thread w <= x < thread w + 24) ->
    outside (objects w) (arrays_of (initial w)) x) in Space.
  pose proof (distinct_areas _ _ Layout) as Apart.
  change (thread w + 24 <= sp w - 56 \/ sp w + 8 <= thread w) in Apart.
  assert (Locations : forall p x, saved rc (initial w) p x ->
    (p = sp w /\ x = read_at S64 (bytes (initial w)) (sp w)) \/
    (p = sp w - 8 /\ x = get_reg S64 RBP (initial w)) \/ (p = sp w - 16 /\ x = thread w) \/
    (p = thread w + 16 /\ x = read_at S64 (bytes (initial w)) (thread w + 16))).
  { intros p x [H|[H|[(d & D & -> & ->)|[(r & d & H & _)|H]]]];
      [left; exact H|right; left; exact H| |exact (False_rect _ H)|right; right; right; exact H].
    change (Some 8 = Some d) in D. injection D as <-. right. right. left.
    split; [change (sp w - 8 - 8 = sp w - 16); lia|reflexivity]. }
  split; [reflexivity|]. exists pl,rc,(read_only w). split; [exact plan_ok|]. split; [exact context_ok|].
  constructor.
  - apply (heap_outside _ _ _ _ _ Data Map). intros p Inside.
    assert (Away : p < sp w - 16 \/ sp w <= p).
    { destruct (Z_lt_ge_dec p (sp w - 16)); [now left|]. destruct (Z_le_gt_dec (sp w) p);
        [now right|]. exfalso. apply Inside, Space. lia. }
    rewrite Bytes. unfold pushed,write_at. repeat rewrite write_bytes_outside by (cbn; lia). reflexivity.
  - intros n k h H. exact (False_rect _ H).
  - split; [exact BP|]. split; [change (stack u = sp w - 8 - 32); lia|].
    split; [now exists 8|]. split; [intros; now apply Rest|].
    intros p x At. rewrite Bytes. unfold pushed.
    destruct (Locations _ _ At) as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];
      repeat rewrite read_write_at_apart by (cbn; lia); try reflexivity;
      rewrite read_write_at_same; apply wrap_small, get_reg_range.
  - intros p H. change (sp w - 8 - 32 <= p < sp w + 8 \/ thread w <= p < thread w + 24) in H.
    apply Space. lia.
  - intros p x At i R. apply Space. destruct (Locations _ _ At) as [H|[H|[H|H]]]; lia.
Qed.

(** ## The compiler theorem for this module

    The only block has no instructions whose operands lowering could
    drop. The function calls no helper, so we impose no condition on
    the runtime. The caller still supplies the stack and thread record. *)

Definition covered (program : Syntax.module) := program = md.
Definition honest (_ : linkage) := True.

Lemma covered_allocates program : covered program -> plain_module program /\ no_dropped_reads program.
Proof.
  intros ->. split.
  - intros g [E|[]]. injection E as <-. reflexivity.
  - intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [B|[]]. subst b. intros [].
Qed.

Lemma builds : compiles_to_amd64 md code.
Proof. exists outputs. split; [exact compiled|]. split; [reflexivity|vm_compute; reflexivity]. Qed.
