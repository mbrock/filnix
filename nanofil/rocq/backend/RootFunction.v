(** The runtime returns a function address without collecting. Only
    the call's scratch bytes can change, so the [[getter]] retains
    every root in the public map. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditDecode Amd64File Amd64Checks
  Amd64AuditCompiler Amd64NativeHeap Amd64GetterCold Amd64AuditRegisters Amd64AuditTransfer
  Located Gimso SelectTerms SelectRep SelectFile SelectDriver SelectRuntime SelectRetained
  SelectPoll SelectGetter SelectRouting SelectCold SelectGetterRoots.
From Backend Require PacketRoot PacketTransfer ProviderLoan BufferEntry ColdOrigin FunctionImage.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** A direct call fixes the kind of its target. For a name that the
    file only copies, the entry inventory tells the [[getter]] which
    kind of pointer to return. *)
Lemma classify w md c n : PacketRoot.Generic.ready w md c -> value_only_import md n \/ outside_name md n ->
  (value_only_import md n /\ exists g flag, imported_data w n = Some (g,flag)) \/
  (imported w n = true /\ exists b, function_lower w n = Some b).
Proof.
  intros Ready [Value|Outside].
  - destruct (PacketRoot.Generic.initial_imported_value _ _ _ Ready n Value) as [(g & flag & obj & Row & _)|Fn].
    + left. split; [exact Value|now exists g,flag].
    + now right.
  - right. exact (PacketRoot.Generic.initial_import _ _ _ Ready n Outside).
Qed.

Theorem call {E : OpenIR.effect} {result : FileCall.exit_contract} w md {rt os}
    (a : addresses rt (output_lines os)) (mode : routing a) ge rep c l pc u n K ro arrays :
  let run := run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c in
  let d := PacketTransfer.physical c in let s := call_machine c in let name := getter_symbol (name_text n) in
  PacketRoot.Generic.ready w md c -> honest w rt -> (imported w n = true /\ exists b, function_lower w n = Some b) ->
  (forall b, function_lower w n = Some b -> Term.lookup n (ge_globals ge) = Some (mkPtr b (Fn n))) ->
  nth_error (output_lines os) pc = Some (ins0 "call" [plt name]) ->
  stays mode (ins0 "call" [plt name]) u -> label_pc (output_lines os) name = None ->
  FunctionImage.room c u -> retained_on w md c l u K ro arrays -> entry_roots w c l K u ->
  (forall t, kept_regs u t caller_saved -> mapped t = mapped u ->
    (forall x, ~ (limit s - stack_slack <= x < stack u) -> bytes t x = bytes u x) -> intact w d u t) ->
  (forall t, getter_return w md ge d n u l K ro t -> run (cuts os md (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros run d s name Ready H (Import & b & Row) Lookup Here Route External (Range & Align & Limit & Low & Sep & Access) State Roots Keep Next.
  pose proof (history_at _ _ _ _ _ _ _ _ State) as Hist.
  destruct (external_get _ _ H n b u _ Import Row Hist Align ltac:(lia) (Access 8 ltac:(now left)))
    as (t & Call & Map & Bytes & Saved & AX & DX).
  eapply routed_line; [exact Here|exact Route| |].
  - exists (Basic (Invoke name)). split.
    + unfold file_decode. change (local_call _ _) with (label_pc (output_lines os) name). now rewrite External.
    + intros p len need Touch. rewrite file_attempted_basic in Touch. injection Touch as <- <- <-.
      left. left. fold (stack u). rewrite wrap_small; [unfold stack_slack; lia|].
      pose proof (get_reg_range S64 RSP u). unfold stack in *. lia.
  - intro h. pose proof (external_plt a h pc _ u External ltac:(discriminate) ltac:(discriminate)) as Step.
    unfold ins0 in Step. rewrite Step.
    unfold helper_result. fold name in Call. rewrite Call. exists l. split; [apply rt_refl|]. apply Next.
    rewrite Limit in Bytes. fold s in Bytes,Low,Range.
    assert (Change : private_change s u t) by (intros x Away; split; [apply Bytes; lia|now rewrite Map]).
    destruct (PacketRoot.Generic.private_stable _ _ _ Ready _ _ _ Hist Change) as [After Lock].
    exists b,(Fn n),K,ro,arrays. split; [exact (Lookup b Row)|]. split; [now apply Keep|]. split.
    + left. apply read_at_agree. intros i I. cbn in I. apply Bytes. pose proof (proj1 (proj2 (proj2 Roots))). lia.
    + split; [exact (eq_trans Lock (proj1 (proj2 Roots)))|]. split; [exact AX|]. split; [exact DX|].
      split; [split; auto|]. split.
      * apply ProviderLoan.retained. exact (retained_change_by _ _ _ _ _ _ _ _ _
          (ColdOrigin.source_preservation _ _ _ (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) State Map Change).
      * right. left. exists n. split; [reflexivity|]. split; [exact Row|exact (proj2 (linked_functions _ _ H _ _ Row) _ _ After)].
Qed.
