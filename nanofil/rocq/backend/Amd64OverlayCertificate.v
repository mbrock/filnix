(** We generate a certificate alongside a block that
    stores a word, derives a pointer and then changes
    fields of the word. The first store needs the full
    check. Each later store gets its permission from that
    check, even when it uses a nonzero offset. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Emit Regs Amd64Machine
  Amd64AuditClaims Amd64AuditABIRun Amd64AuditInterface Amd64AuditSafety
  Amd64Survives Amd64StaticUsesLines Amd64ByteFamily
  Amd64EmitSafety Amd64EmitBounds Amd64EmitPair
  Amd64Patch Amd64PatchValid Amd64PatchFuse Amd64PatchPlan Amd64PatchBlocks
  Amd64PatchBody Amd64PatchCode Amd64PatchEntry Amd64PatchStore Amd64PatchPath Amd64PatchCertificate
  Amd64EmitBuffer Amd64EmitValidate Amd64Compiled Amd64BufferModule
  Amd64Overlay Amd64OverlayFinal Amd64OverlayFuse Amd64OverlayFrame
  Amd64OverlayBlocks Amd64OverlayCode Amd64OverlayTable.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition in_r11 rc dst :=
  match nm_find dst (rc_reg rc) with Some HR11 => true | _ => false end.

Definition explain_overlay rc blocks :=
  match blocks with
  | [mkEBlock _ []
       (EPlain _ (PInst (FFused (Check 0 8 Write 1)
         (AStore Wl 0 (Const x) (AtValue (Tmp src))))) ::
        EPlain _ (PInst (FPlain (Flight dst Add
          [FAddress (Tmp base);FValue (Const _)] (LowerOf (Tmp lower))))) :: rest)
       (EJumpPlain (PReturnVoid Registers))] =>
      if in_r10 rc src && in_r11 rc dst && name_eqb base src && name_eqb lower src
      then option_map (fun chunks =>
        let rows := over_entry_rows ++ buffer_checks 8 ++ first_rows 8 (choose_store x)
          ++ [Some (between_fields 8)] ++ List.concat chunks ++ return_rows in
        pair_rows patch_prefix rows (patch_gap 8) over_report_rows over_tail)
        (all_some (explain_field rc 8) rest)
      else None
  | _ => None
  end.

Definition certify_overlay (_ : Syntax.module) (_ : func) pl rc (_ : list line) (_ : interface) :=
  explain_overlay rc (allocated_blocks pl).

Lemma over_explained sy fs i :
  all_some (explain_field (over_rc sy false) 8) (field_insts i fs) =
  Some (map (field_rows 8) fs).
Proof.
  revert i. induction fs as [|[[] d v] fs IH]; intro i.
  { reflexivity. }
  all: cbn [map field_insts all_some]; rewrite IH; reflexivity.
Qed.

Lemma over_produced md sy code it x d fs :
  certify_overlay md (over_function x d fs) (over_plan x d fs) (over_rc sy false) code it =
  Some (over_table (choose_store x) fs).
Proof.
  unfold certify_overlay. rewrite over_selected.
  cbn [over_eblocks over_instructions patch_check patch_pointer flight explain_overlay].
  rewrite over_explained.
  change (in_r10 (over_rc sy false) (TAtom "p")) with true.
  change (in_r11 (over_rc sy false) (TAtom "a")) with true.
  cbn [andb option_map]. rewrite <- flat_map_concat_map. reflexivity.
Qed.

(** ## The emitter theorem

    The hypothesis about the input fixes the instruction
    forms. It contains no bounds on the fields or the
    pointer addition. Validation supplies both and the
    allocator supplies the register map. *)

Theorem overlays_certified : certifies overlays certify_overlay.
Proof.
  intros md Valid (x & d & w & y & fs & ->) f [Member|[]] sy.
  injection Member as <-.
  pose proof (over_offset _ _ _ _ _ Valid) as Range.
  pose proof (over_bounds _ _ _ Valid) as Fits.
  set (fields := Field w d y :: fs).
  exists (over_plan x d fields), (over_rc sy false), (over_listing (choose_store x) d fields),
    over_interface, (over_table (choose_store x) fields).
  split; [now apply over_lower|].
  split; [now apply over_context|].
  split; [now apply over_emitted|].
  split; [now apply over_compiled|].
  split; [now apply over_contract|].
  split; [apply over_produced|].
  apply over_checked; [exact Range|exact Fits|apply store_fits].
Qed.

Lemma over_no_thunks sy x d fs :
  module_thunk_calls sy (over_module x d fs) = [].
Proof.
  unfold module_thunk_calls, over_module, over_function, over_insts.
  cbn [flat_map fn_blocks b_insts map app flight].
  induction fs; [reflexivity|exact IHfs].
Qed.

Theorem overlay_output x d w y fs :
  let fields := Field w d y :: fs in
  let md := over_module x d fields in
  valid md = Some true ->
  certified_output certify_overlay md (over_function x d fields) over_interface
    (over_listing (choose_store x) d fields).
Proof.
  intros fields md Valid.
  eapply certified_single.
  - exact overlays_certified.
  - exact Valid.
  - exists x,d,w,y,fs. reflexivity.
  - exact (over_compiled _ _ _ _ _ _ Valid).
  - exact (over_contract _ _ _ _ _ _ Valid).
  - apply over_no_thunks.
Qed.
