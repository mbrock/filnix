(** The call instruction must reach the body whose arguments we
    checked. A local function has two labels. Its callers can skip
    the public argument moves when they already use the private ABI. *)

From Stdlib Require Import String List Bool Arith ZArith Lia.
From Nanofil Require Import Term Syntax Semantics Steps.
From Backend Require Import Asm Plan Layout Emit Regs Amd64ProcedureLoop Amd64Labels
  Amd64StaticUsesLines Amd64Survives Amd64AuditCompiler Amd64Compiled SelectLayout SelectDriver SelectWindows.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma public_target os i f pl rc : listing os i f pl rc -> unique_labels (output_lines os) = true ->
  label_pc (output_lines os) (impl_symbol (pl_sig pl) (cx_name (rc_cx rc))) =
    Some (start os (Item i f pl rc Entry)).
Proof.
  intros [tail File] Unique. unfold head,allocated_head in File.
  assert (Symbols : symbol_lines (entry_plan f pl) (rc_cx rc) = symbol_lines pl (rc_cx rc)).
  { unfold entry_plan,share_param_lowers. destruct (shared_flights f); reflexivity. }
  set (sym := impl_symbol (pl_sig pl) (cx_name (rc_cx rc))).
  assert (Pre : exists before, output_lines (firstn i os) ++ symbol_lines pl (rc_cx rc) = before ++ [label sym]).
  { exists (output_lines (firstn i os) ++ [Dir (DSection SText); p2align 4] ++
      linkage_globl (pl_linkage pl) sym ++ [Dir (DType (LSym sym) (LSym "function"))]).
    unfold symbol_lines,sym. now rewrite <- !app_assoc. }
  destruct Pre as [before Pre]. rewrite Symbols,(app_assoc _ (symbol_lines _ _) _),Pre in File.
  rewrite <- (app_assoc before), <- (app_assoc before) in File.
  rewrite (label_pc_at _ _ _ _ Unique File). cbn [start index fn lowered context action].
  rewrite Symbols,Pre,length_app. cbn [length]. f_equal. lia.
Qed.

Definition body_label f pl rc := if has_private_entry (entry_plan f pl)
  then private_label (cx_name (rc_cx rc)) else impl_symbol (pl_sig pl) (cx_name (rc_cx rc)).

Lemma body_target os md ge n f pl rc :
  ge_module ge = md -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  find_direct n md = Some (Defined f) -> setjmp_func f = false ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  find_fn ge n = Some (Defined f) /\ exists i,
    let body := Item i f pl rc (if has_private_entry (entry_plan f pl) then PrivateEntry else Entry) in
    In body (items md) /\ listing os i f pl rc /\ label_pc (output_lines os) (body_label f pl rc) = Some (start os body) /\
    entry_at os md (start os body) = true /\ cuts os md (start os body) = true.
Proof.
  intros Env Built Unique Find Plain Plan Ctx. split; [unfold find_fn; now rewrite Env,Find|].
  destruct (In_nth_error _ _ (find_direct_in _ _ _ Find)) as [i At].
  destruct (emitted_listing _ _ _ _ Built At Plain) as (p & r & Lower & Alloc & Listed).
  rewrite Plan in Lower. injection Lower as <-. rewrite Ctx in Alloc. injection Alloc as <-.
  exists i. intros body. assert (X : In body (items md)).
  { apply item_origin. exists i,f,pl,rc. split; [exact At|]. split; [exact Plain|]. split; [exact Plan|]. split; [exact Ctx|].
    unfold function_items,body. destruct (has_private_entry _); [right|]; now left. }
  split; [exact X|]. split; [exact Listed|]. split.
  - unfold body_label,body. destruct (has_private_entry _) eqn:Private.
    + now apply private_target.
    + now apply public_target.
  - split; [|apply (cut_member os md body); [exact X|now left]].
    apply existsb_exists. exists body. split; [exact X|]. unfold body. destruct (has_private_entry _); apply Nat.eqb_refl.
Qed.
