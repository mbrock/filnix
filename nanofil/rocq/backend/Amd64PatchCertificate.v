(** The allocated backend produces a safety certificate
    for every validated patch. We read the chosen address
    register and the instructions in the plan. From those
    we build the rows that the existing AMD64 checker
    accepts for the actual emitted lines.

    The theorem covers an arbitrary list of integer
    updates. It requires the span to fit the immediate
    of the native check. The validator supplies all lower
    bounds and every field's upper bound. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Emit Regs Amd64Machine
  Amd64AuditClaims Amd64AuditABIRun Amd64AuditInterface Amd64AuditSafety
  Amd64Survives Amd64StaticUsesLines Amd64ByteFamily
  Amd64EmitSafety Amd64EmitBounds Amd64EmitPair
  Amd64Patch Amd64PatchValid Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks
  Amd64PatchBody Amd64PatchCode Amd64PatchEntry Amd64PatchStore Amd64PatchPath.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


(** ## Explaining each instruction

    The fused instruction gives the checked size and
    the first literal. Each later instruction contributes
    its own rows using the width, displacement and literal
    from the plan. A different register assignment would
    need different facts at the boundaries of those rows. *)

Definition in_r10 rc src :=
  match nm_find src (rc_reg rc) with Some HR10 => true | _ => false end.

Definition explain_field rc n ei :=
  match ei with
  | EPlain _ (PInst (FReused (AStore w d (Const v) (AtValue (Tmp src))))) =>
      if in_r10 rc src then
        match w with
        | Wb => Some (field_rows n (Field ByteField d v))
        | Wh => Some (field_rows n (Field HalfField d v))
        | Ww => Some (field_rows n (Field IntField d v))
        | Wl => Some (field_rows n (Field LongField d v))
        | _ => None
        end
      else None
  | _ => None
  end.

Definition explain_patch rc blocks :=
  match blocks with
  | [mkEBlock _ [] (EPlain _ (PInst (FFused (Check 0 n Write 1)
        (AStore Wl 0 (Const x) (AtValue (Tmp src))))) :: rest)
        (EJumpPlain (PReturnVoid Registers))] =>
      if in_r10 rc src then
        option_map (fun chunks =>
          let body := entry_rows ++ full_rows patch_ready RCX patch_cx (patch_kind n) ++
                      first_rows n (choose_store x) ++ List.concat chunks ++ return_rows in
          pair_rows patch_prefix body (patch_gap n) (report_rows n) (patch_tail n))
          (all_some (explain_field rc n) rest)
      else None
  | _ => None
  end.

Definition certify_patch (_ : Syntax.module) (_ : func) pl rc (_ : list line) (_ : interface) :=
  explain_patch rc (allocated_blocks pl).

Lemma explain_fields sy n i fs :
  all_some (explain_field (patch_rc sy false) n) (field_insts i fs) =
  Some (map (field_rows n) fs).
Proof.
  revert i. induction fs as [|[[] d v] fs IH]; intro i.
  { reflexivity. }
  all: cbn [map field_insts all_some]; rewrite IH; reflexivity.
Qed.

Lemma explain_plan md sy code it n x fs :
  certify_patch md (patch_function n x fs) (patch_plan n x fs) (patch_rc sy false) code it =
  Some (patch_table n (choose_store x) fs).
Proof.
  unfold certify_patch. rewrite patch_selected.
  cbn [patch_eblocks patch_instructions patch_check patch_pointer explain_patch].
  rewrite explain_fields. cbn [option_map]. rewrite <- flat_map_concat_map. reflexivity.
Qed.

(** ## From IR validation to native safety

    Validation is the only success test in the premises.
    The proof includes successful lowering, the actual
    register assignment, the listing and the acceptance
    of the proposed table. The checker then supplies the
    safety theorem for the fast entry. *)

Theorem patches_certified : certifies patches certify_patch.
Proof.
  intros md Valid (n & x & fs & Size & ->) f [Member|[]] sy.
  injection Member as <-.
  destruct (patch_bounds _ _ _ Valid) as [Lo Good].
  exists (patch_plan n x fs), (patch_rc sy false), (patch_listing n (choose_store x) fs),
    patch_interface, (patch_table n (choose_store x) fs).
  split; [now apply patch_lower|].
  split; [apply patch_context|].
  split; [apply patch_emitted|].
  split; [now apply patch_compiled|].
  split; [now apply patch_contract|].
  split; [apply explain_plan|].
  apply patch_table_checked; [now split|exact Good|apply store_fits].
Qed.

Theorem patches_safe md :
  valid md = Some true -> patches md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  exists code it, item_code_allocated sy (IFunc f) = Some code /\
    function_interface sy f = Some it /\ safe_entry sy f it code.
Proof. exact (certified_safe _ _ patches_certified md). Qed.
