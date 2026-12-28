(** The certificate producer reads the selected
    instructions and the physical homes from the plan.
    It can recognize a fused addition, a register reused
    in place and either order of the two registers. The
    checker independently tests the resulting rows against
    the emitted assembly.

    The main theorem starts with the validator's answer
    for the checked IR. It requires no register map and
    no hypotheses about which permissions have reached
    the second guard. *)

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
  Amd64OverlayBlocks Amd64OverlayCode Amd64OverlayTable Amd64Access Amd64TwinWords Amd64TwinValid Amd64TwinFuse
  Amd64TwinPlan Amd64TwinBlocks Amd64TwinLayout Amd64TwinBody Amd64TwinCode
  Amd64TwinEntry Amd64TwinStores Amd64TwinTable.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition read_form rc :=
  match nm_find (TAtom "p") (rc_reg rc),nm_find (TAtom "a") (rc_reg rc) with
  | Some HR10,None => Some InlineAddress
  | Some HR10,Some HR10 => Some InPlace
  | Some HR10,Some HR11 => Some (Separate Base)
  | Some HR11,Some HR10 => Some (Separate Derived)
  | _,_ => None
  end.

Definition read_destination ei : option write_to :=
  match ei with
  | EPlain _ (PInst (FReused (AStore Wl 0 (Const v) (AtValue (Tmp (TAtom "p")))))) =>
      Some (Base,v)
  | EPlain _ (PInst (FReused (AStore Wl 0 (Const v) (AtValue (Tmp (TAtom "a")))))) =>
      Some (Derived,v)
  | _ => None
  end.

Definition read_guard c : option (option bound) :=
  match c with
  | Check 0 8 Write 1 => Some None
  | HalfCheck b 0 8 Write 1 => Some (Some b)
  | _ => None
  end.

Definition explain_second form x ins :=
  match ins with
  | EFlightFused _ _ _ Add [_;FValue (Const d)] _ _
       (AStore Wl 0 (Const y) _) :: rest =>
      option_map (twin_table form x d y None) (all_some read_destination rest)
  | EPlain _ (PInst (FPlain (Flight _ Add [_;FValue (Const d)] _))) ::
    EPlain _ (PInst (FFused c (AStore Wl 0 (Const y) _))) :: rest =>
      match read_guard c with
      | Some side => option_map (twin_table form x d y side) (all_some read_destination rest)
      | None => None
      end
  | _ => None
  end.

Definition explain_twin rc blocks :=
  match read_form rc,blocks with
  | Some form,[mkEBlock _ []
       (EPlain _ (PInst (FFused (Check 0 8 Write 1) (AStore Wl 0 (Const x) _))) :: ins)
       (EJumpPlain (PReturnVoid Registers))] => explain_second form x ins
  | _,_ => None
  end.

Definition certify_twin (_ : Syntax.module) (_ : func) pl rc (_ : list line) (_ : interface) :=
  explain_twin rc (allocated_blocks pl).

Lemma reads_form sy form : read_form (twin_rc sy false form) = Some form.
Proof. now destruct form as [| |[]]. Qed.

Lemma reads_stores i ws :
  all_some read_destination (subsequent i ws) = Some ws.
Proof.
  revert i. induction ws as [|[[|] x] ws IH]; intro i; [reflexivity| |].
  all: cbn [subsequent all_some]; now rewrite IH.
Qed.


Lemma twin_produced md sy code it x d y side ws :
  let form := addresses side ws in
  certify_twin md (twin_function x d y side ws) (twin_plan x d y side ws)
    (twin_rc sy false form) code it = Some (twin_table form x d y side ws).
Proof.
  intro form. unfold certify_twin, explain_twin. rewrite twin_selected, reads_form.
  cbn [twin_eblocks twin_instructions patch_check].
  destruct (combines side ws) eqn:Test.
  - assert (Full : side = None) by (destruct side; [discriminate|reflexivity]).
    subst side. cbn [explain_second combined_store word_store].
    now rewrite reads_stores.
  - destruct side; cbn [flight explain_second twin_guard word_store aligned_check read_guard];
      now rewrite reads_stores.
Qed.

(** ## From validation to the emitted function

    The earlier check supplies the missing inequality
    when the second guard omits a bound. The register
    allocator has already accounted for every destination
    in the list of later stores. *)

Theorem twins_certified : certifies twin_words certify_twin.
Proof.
  intros md Valid (x & d & y & side & ws & Fits & Nonzero & ->) f [Member|[]] sy.
  injection Member as <-.
  set (form := addresses side ws).
  exists (twin_plan x d y side ws), (twin_rc sy false form),
    (twin_listing form x d y side ws), (twin_interface form),
    (twin_table form x d y side ws).
  split; [now apply twin_lower|].
  split; [now apply twin_context|].
  split; [now apply twin_emitted|].
  split; [now apply twin_compiled|].
  split; [now apply twin_contract|].
  split; [apply twin_produced|].
  apply twin_checked; [exact Fits| |apply stores_retained].
  exact (twin_justified _ _ _ _ _ Fits Valid).
Qed.

Lemma twin_no_thunks sy x d y side ws :
  module_thunk_calls sy (twin_module x d y side ws) = [].
Proof.
  unfold module_thunk_calls, twin_module, twin_function, twin_insts. destruct side.
  all: cbn [flat_map fn_blocks b_insts map app flight second_check];
    induction ws; [reflexivity|exact IHws].
Qed.

Theorem twin_output x d y side ws :
  let form := addresses side ws in
  let md := twin_module x d y side ws in
  (-2147483648 <= d <= 2147483647)%Z -> d <> 0 ->
  valid md = Some true ->
  certified_output certify_twin md (twin_function x d y side ws)
    (twin_interface form) (twin_listing form x d y side ws).
Proof.
  intros form md Fits Nonzero Valid. eapply certified_single.
  - exact twins_certified.
  - exact Valid.
  - exists x,d,y,side,ws. now split.
  - exact (twin_compiled _ _ _ _ _ _ Fits Nonzero).
  - exact (twin_contract _ _ _ _ _ _ Fits Nonzero).
  - apply twin_no_thunks.
Qed.


Theorem twin_words_safe md :
  valid md = Some true -> twin_words md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  exists code it, item_code_allocated sy (IFunc f) = Some code /\
    function_interface sy f = Some it /\ safe_entry sy f it code.
Proof. exact (certified_safe _ _ twins_certified md). Qed.
