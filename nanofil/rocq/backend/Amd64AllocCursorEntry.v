(** We run the range checker on the selected procedure
    and recover the original allocation contract. A
    payload permission must come from an argument or
    from an actual earlier call to the allocator on
    this execution. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout Regs Compile Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopAttempt Amd64Poll
  Amd64Labels Amd64Compiled Amd64CompiledMemory Amd64AuditWorld
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64AuditEffectProof
  Amd64AuditPermit Amd64AuditCheck Amd64AuditControl Amd64AuditInterface
  Amd64AuditSafety Amd64AuditPiece Amd64AuditModule Amd64AuditSelected
  Amd64AuditAlloc Amd64AuditAllocCall Amd64AuditAllocStep Amd64AuditAllocRun
  Amd64AuditAllocCompiler Amd64NativeReuseSetup Amd64CursorTransfer Amd64CursorRules
  Amd64AllocCursor.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ## The proposed ranges

    We look up the actual registers and stack slots in
    the compiler's plan. Rules for an unrelated function
    cannot furnish the placement of these instructions. *)

Definition calls_allocator l :=
  match l with
  | Ins "call" None [OPlt (LSym name)] =>
      String.eqb name alloc_plain || String.eqb name alloc_aligned
  | _ => false
  end.

Definition result_rules md f :=
  let sy := module_symbols md in
  match lower_function sy f with
  | Some pl =>
      match cursor_emitter sy f pl with
      | Some (ReuseAllocated rc) => cursor_rules sy md f pl rc
      | _ => []
      end
  | None => []
  end.

Lemma result_rules_ok md f : Forall rule_ok (result_rules md f).
Proof.
  unfold result_rules. cbv zeta.
  destruct (lower_function _ _) as [pl|]; [|constructor].
  destruct (cursor_emitter _ _ _) as [[rc|cx]|]; try constructor.
  apply cursor_rules_ok.
Qed.

Definition result_entry rounds md p :=
  let spec := entry_spec p in
  let code := entry_code p in
  existsb calls_allocator code &&
    check_results rounds (result_rules md (entry_function p))
      (bounds spec) code (symbol spec) (context spec).

(** ## Permissions at every attempted instruction

    We use the enriched row for the step that needs
    the new facts. The allocation theorem supplies
    the effects of the actual instruction, including
    register preservation on return. *)

Theorem result_permissions rounds md p :
  function_interface (module_symbols md) (entry_function p) = Some (entry_spec p) ->
  result_entry rounds md p = true ->
  allocation_safe_entry (module_symbols md) (entry_function p) (entry_spec p) (entry_code p).
Proof.
  intros Spec Checked w rt hs Layout Poll Handler tick pc v Seen.
  apply andb_true_iff in Checked as [_ Check].
  destruct (results_checked _ _ _ _ _ _ Check) as [Free Table].
  pose proof (result_rules_ok md (entry_function p)) as Rules.
  destruct (result_reached _ _ _ _ _ _ _ _ _ Layout Poll Handler Free Rules Table _ _ _ Seen)
    as (row & _ & Holds & Certified).
  split; [exact (allocation_intact _ _ _ _ _ _ _ _ _ Layout Free Holds)|].
  intros name suffix args At.
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Certified At)
    as (op & post & Decode & Accepted & _).
  pose proof (after_result_sound _ _ _ _ _ _ _ _ _ _ pc Layout Poll Handler Free Rules Holds)
    as More.
  destruct (allocation_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Poll Handler Free
    Seen More Accepted) as (event & Past & Known & Reason).
  destruct (allocation_operands _ _ _ _ _ _ _ Reason) as [Direct Calls].
  exists op. split; [exact Decode|]. split; [exact Direct|]. split; [exact Calls|]. split.
  - intros addr n need Touch.
    exact (allocation_permissions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Spec Layout Free Past Reason Touch).
  - intros act t Step. rewrite (audit_decode_sound rt _ _ _ _ Decode) in Step.
    split; [exact (audit_effect _ _ _ _ _ _ Step)|]. split.
    + pose proof (allocation_after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Layout Poll Handler Free Seen At Decode Past Known Reason Step) as After.
      exact (allocation_intact _ _ _ _ _ _ _ _ _ Layout Free After).
    + intros target ->.
      exact (allocation_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Free Past Known Reason Step).
Qed.

(** ## The whole file

    The earlier allocation can lie in another block
    of this procedure. We translate that visit and the
    current one by the same number of assembly lines. *)

Lemma allocation_in_file outputs item p sy :
  selected_control_for allocation_helpers outputs item p ->
  allocation_safe_entry sy (entry_function p) (entry_spec p) (entry_code p) ->
  allocation_safe_entry sy (entry_function p) (entry_spec p) (entry_file p).
Proof.
  intros (Whole & Unique & _ & Confined & _) Piece. rewrite Whole in Unique |- *.
  intros w rt hs Layout Poll Handler tick pc v Seen.
  destruct (Confined _ _ _ _ _ _ Seen) as (off & -> & Inside & Here).
  destruct (Piece _ _ _ Layout Poll Handler _ _ _ Here) as (Safe & Instructions).
  split; [exact Safe|]. intros name suffix args At. rewrite piece_line in At by exact Inside.
  destruct (Instructions _ _ _ At) as (op & Decode & Direct & Calls & Permit & Effects).
  exists op. split; [exact Decode|]. split; [exact Direct|]. split; [exact Calls|].
  split; [|exact Effects]. intros addr n need Touch q.
  destruct (Permit _ _ _ Touch) as [Allowed Grants]. split; [exact Allowed|]. intro PayloadUse.
  destruct (Grants PayloadUse) as [Input|Prior]; [now left|].
  right. exact (prior_grant_file _ _ _ _ _ _ _ _ _ _ _ _ _ Unique Prior).
Qed.

Definition select_result rounds md outputs item :=
  select_entry_for allocation_helpers rounds (result_entry rounds md) md outputs item.

Theorem select_result_sound rounds md outputs item p :
  select_result rounds md outputs item = Some p ->
  selected_at md outputs item p /\ selected_control_for allocation_helpers outputs item p /\
  allocation_safe_entry (module_symbols md) (entry_function p) (entry_spec p) (entry_code p) /\
  allocation_safe_entry (module_symbols md) (entry_function p) (entry_spec p) (entry_file p).
Proof.
  intro Found. destruct (select_entry_for_sound _ _ _ _ _ _ _ Found) as (At & Control & Good).
  pose proof (result_permissions _ _ _ (proj1 (proj2 (proj2 At))) Good) as Safe.
  split; [exact At|]. split; [exact Control|]. split; [exact Safe|].
  exact (allocation_in_file _ _ _ _ Control Safe).
Qed.
