(** Which argument gave a procedure permission to access
    a heap object? We trace every grant to a pointer
    parameter in the final IR. Its lower bound either
    arrived in an argument register or occupied a
    particular word on the caller's stack.

    We also account for loads from the caller's own
    argument area. These loads can read only the bytes
    of a single declared input. A store can never use
    this permission. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate.
From Backend Require Import Asm Plan Abi Layout Emit Regs Checks Compile
  Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Asm Amd64Flow
  Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditEffect Amd64AuditEffectProof
  Amd64AuditPermit Amd64AuditAccess Amd64AuditCheck Amd64AuditRun
  Amd64AuditABI Amd64AuditInterface Amd64AuditCompiler Amd64AuditSafety
  Amd64AuditArguments Amd64AuditIncoming Amd64AuditIncomingCompiler
  Amd64AuditSelected Amd64AuditPointerArguments Amd64AuditPointerView
  Amd64AuditPointerRun Amd64AuditPointerCompiler Amd64AuditPointerSelected.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The lower bound at entry

    An extra root must come from the second word of a
    declared pointer. We identify the actual stack offset
    and the bytes it contained on entry. *)

Definition stack_grant sy f w p n need alignment :=
  exists pl d i r obj, lower_function sy f = Some pl /\
    In (P,d) (body_params f) /\ 0 <= i /\
    In (Wf L (SrcSlot (KLower (KTmp d))),LocStack i)
      (combine (pl_incoming pl)
        (fst (fst (typed_locations (pl_incoming pl) (pl_return pl))))) /\
    named_slot (pointer_offsets f) r = Some (argument_offset i,LowerWord) /\
    let base := read_at S64 (bytes (initial w)) (sp w + argument_offset i) in
    object_region (root_id w r) (m_regions (objects w)) = Some obj /\
    base <= p /\ p + n <= r_end obj /\
    access_res (objects w) p (authority w r) n need alignment = Some ok.

Definition parameter_grant sy f a w p n need alignment :=
  granted_by_argument sy f a w p n need alignment \/
  stack_grant sy f w p n need alignment.

Theorem pointer_parameter_permission sy f spec w p n need alignment :
  function_interface sy f = Some spec ->
  admitted_payload (pointer_bounds (pointer_offsets f) (bounds spec))
    (pointer_view (pointer_offsets f) w) p n need alignment ->
  parameter_grant sy f (bounds spec) w p n need alignment.
Proof.
  intros Spec (root & obj & Member & Access).
  apply in_app_or in Member as [Reg|Slot].
  - left. apply (argument_permission _ _ _ _ _ _ _ _ Spec).
    destruct (interface_pointers _ _ _ Spec) as (pl & _ & Roots & _).
    exists root,obj. split; [exact Reg|].
    rewrite Roots in Reg. unfold root_word in Access.
    rewrite <- (scratch_unused _ _ root (register_root_external _ _ Reg)) in Access.
    exact Access.
  - right. destruct (parameter_stack_root _ _ _ _ Spec Slot)
      as (pl & d & i & Lower & Param & Ok & Named & Word).
    exists pl,d,i,root,obj. split; [exact Lower|]. split; [exact Param|].
    split; [exact Ok|]. split; [exact Word|]. split; [exact Named|].
    rewrite (scratch_word _ _ _ _ _ Named) in Access. exact Access.
Qed.

(** ## The caller's argument area

    A stack input is a scalar parameter or a word of a
    pointer. The ABI must assign that word to the specific
    slot the load reads. *)

Definition declared_word sy f base :=
  exists pl d k i word, lower_function sy f = Some pl /\
    In (k,d) (body_params f) /\ 0 <= i /\ base = argument_offset i /\
    (((k = W \/ k = L) /\ word = Wf k (SrcSlot (KTmp d))) \/
     (k = P /\ exists part, word = pointer_source d part)) /\
    In (word,LocStack i)
      (combine (pl_incoming pl)
        (fst (fst (typed_locations (pl_incoming pl) (pl_return pl))))).

Theorem pointer_input_declared sy f spec base :
  function_interface sy f = Some spec ->
  In base (pointer_inputs (pointer_offsets f) (argument_offsets f)) ->
  declared_word sy f base.
Proof.
  intro Spec. destruct (interface_pointers _ _ _ Spec) as (pl & Lower & _ & Pairs & Args).
  rewrite Pairs,Args. intro Input. apply in_app_or in Input as [Scalar|Pointer].
  - destruct (stack_argument_spec _ _ _ _ Lower Scalar)
      as (k & d & i & Class & Param & Ok & -> & Word).
    exists pl,d,k,i,(Wf k (SrcSlot (KTmp d))).
    split; [exact Lower|]. split; [exact Param|]. split; [exact Ok|].
    split; [reflexivity|]. split; [left; now split|exact Word].
  - apply in_map_iff in Pointer as ([d part] & Eq & Slot). cbn [fst] in Eq. subst d.
    destruct (stack_pointer_spec _ _ _ _ _ Lower Slot) as (d & i & Param & Ok & -> & Word).
    exists pl,d,P,i,(pointer_source d part).
    split; [exact Lower|]. split; [exact Param|]. split; [exact Ok|].
    split; [reflexivity|]. split; [right; split; [reflexivity|now exists part]|exact Word].
Qed.

(** ## Every attempted operand

    We recover the permission before assuming that an
    instruction can finish. The address, width and mode
    are those of the decoded machine instruction. *)

Definition stack_read sy f w addr p n need :=
  need = Read /\ area_of addr = Frame /\
  exists base, declared_word sy f base /\
    sp w + base <= p /\ p + n <= sp w + base + 8.

Definition parameter_access sy f a w v op :=
  (forall addr index, touches op <> IndexedRead addr index) /\
  forall addr n need, touches op = Operand addr n need ->
    let p := effective_address addr v in
    0 < n /\ 0 <= p /\ p + n <= size_modulus S64 /\
    (allowed (pointer_bounds (pointer_offsets f) a) (pointer_view (pointer_offsets f) w)
       p n need \/ stack_read sy f w addr p n need) /\
    (area_of addr = Payload ->
      parameter_grant sy f a w p n need (alignment_of op)).

Lemma pointer_operand sy f spec rt h w l v :
  function_interface sy f = Some spec ->
  pointer_attempt (pointer_offsets f) (argument_offsets f) rt h (bounds spec) w l v ->
  exists op, audit_decode l = Some op /\ parameter_access sy f (bounds spec) w v op.
Proof.
  intros Spec [(op & stack & Decode & [_ Permit] & Before & _)|
    (z & ad & dst & Decode & (Area & base & d & Here & Lo & Hi & At & Fits) & _)].
  - exists op. split; [exact Decode|]. split.
    + intros addr index Indexed. rewrite Indexed in Permit. exact Permit.
    + intros addr n need Touch p.
      destruct (Before _ _ _ Touch) as (Allowed & Width & Begin & End & Within & _).
      split; [exact Width|]. split; [exact Begin|]. split; [exact End|].
      split; [now left|]. intro User.
      exact (pointer_parameter_permission _ _ _ _ _ _ _ _ Spec (Within User)).
  - exists (Ordinary (ILoad z ad dst)). split; [exact Decode|]. split.
    + intros addr index. discriminate.
    + intros addr n need Touch p. unfold p.
      pose proof (operand_positive _ _ _ _ Touch) as Width.
      cbn [touches ordinary_footprint] in Touch. injection Touch as <- <- <-.
      rewrite At. split; [exact Width|]. split; [exact (proj1 Fits)|].
      split; [exact (proj2 Fits)|]. split; [|congruence].
      right. split; [reflexivity|]. split; [exact Area|].
      exists base. split; [exact (pointer_input_declared _ _ _ _ Spec Here)|lia].
Qed.

Definition pointer_safe_entry sy f spec code :=
  let ps := pointer_offsets f in
  let args := argument_offsets f in
  let a := bounds spec in
  forall w rt hs, pointer_layout ps args a w -> pointer_contract ps args a w rt ->
  forall tick pc v, arrives rt hs (symbol spec) code (initial w) tick pc v ->
    intact (pointer_bounds ps a) (pointer_view ps w) v /\
    arguments_preserved (pointer_inputs ps args) w v /\
    forall name suffix os, nth_error code pc = Some (Ins name suffix os) ->
    exists op, audit_decode (Ins name suffix os) = Some op /\
      parameter_access sy f a w v op /\
      forall act t, procedure_step rt (hs tick pc) (Ins name suffix os) v = Some (act,t) ->
        instruction_effect v t op /\
        intact (pointer_bounds ps a) (pointer_view ps w) t /\
        arguments_preserved (pointer_inputs ps args) w t /\
        forall target, act = Stop (Returned target) -> pointer_return w target t.

Theorem pointer_entry_permissions sy f spec code :
  function_interface sy f = Some spec ->
  procedure_pointers (pointer_offsets f) (argument_offsets f) (bounds spec) code (symbol spec) ->
  pointer_safe_entry sy f spec code.
Proof.
  intros Spec Checked w rt hs Layout Poll tick pc v Seen.
  destruct (Checked w rt hs Layout Poll tick pc v Seen) as (Intact & Before & Every).
  split; [exact Intact|]. split; [exact Before|]. intros name suffix os At.
  destruct (Every _ _ _ At) as [Attempt Return].
  destruct (pointer_operand _ _ _ _ _ _ _ _ Spec Attempt) as (op & Decode & Permissions).
  exists op. split; [exact Decode|]. split; [exact Permissions|].
  intros act t Step. split.
  - rewrite (audit_decode_sound rt (hs tick pc) _ _ _ Decode) in Step.
    exact (audit_effect _ _ _ _ _ _ Step).
  - split.
    + destruct Attempt as [(o & stack & _ & _ & _ & After)|(z & ad & dst & _ & _ & Read)].
      * exact (proj1 (proj2 (After _ _ Step))).
      * rewrite Read in Step. unfold read_argument in Step.
        destruct (accessible _ _ _); [|discriminate]. injection Step as _ <-.
        eapply preserves_trans; [exact Intact|]. apply preserves_same; reflexivity.
    + split.
      * exact (pointer_step_arguments _ _ _ _ _ _ _ _ _ _ Layout Poll Before Attempt Step).
      * intros target ->. destruct (Return _ _ Step) as [_ Target Stack Registers].
        exact (conj Target (conj Stack (actual_saves _ _ _ Registers))).
Qed.

(** ## The complete assembly file

    The result names the final IR module and the output
    pieces that contain this function. The caller starts at
    the typed label in the concatenation of those pieces. *)

Theorem selected_pointer_safety mode source item result p :
  compiled_pointer mode source item result p ->
  exists md outputs,
    Amd64Compiled.final_module mode source = Some md /\
    Amd64Compiled.force_pieces (module_code_allocated md) = Some outputs /\
    selected_at md outputs item p /\
    pointer_safe_entry (module_symbols md) (entry_function p) (entry_spec p) (output_lines outputs).
Proof.
  intros ((md & outputs & Final & _ & Forced & _ & At & _) & _ & Whole).
  exists md,outputs. split; [exact Final|]. split; [exact Forced|]. split; [exact At|].
  destruct At as (_ & _ & Spec & File).
  rewrite File in Whole. exact (pointer_entry_permissions _ _ _ _ Spec Whole).
Qed.

Corollary no_caller_word_write sy f spec code w rt hs tick pc v name suffix os op addr width :
  pointer_safe_entry sy f spec code ->
  pointer_layout (pointer_offsets f) (argument_offsets f) (bounds spec) w ->
  pointer_contract (pointer_offsets f) (argument_offsets f) (bounds spec) w rt ->
  arrives rt hs (symbol spec) code (initial w) tick pc v ->
  nth_error code pc = Some (Ins name suffix os) ->
  audit_decode (Ins name suffix os) = Some op ->
  touches op = Operand addr width Write ->
  let p := effective_address addr v in
  (p + width <= sp w \/ sp w + 8 <= p) /\
  forall base, In base (pointer_inputs (pointer_offsets f) (argument_offsets f)) ->
    p + width <= sp w + base \/ sp w + base + 8 <= p.
Proof.
  intros Safe Layout Poll Seen At Decode Touch p.
  destruct (Safe _ _ _ Layout Poll _ _ _ Seen) as (_ & _ & Every).
  destruct (Every _ _ _ At) as (actual & Decoded & [_ Each] & _).
  rewrite Decode in Decoded. injection Decoded as <-.
  destruct (Each _ _ _ Touch) as (Positive & _ & _ & [Allowed| [Impossible _]] & _);
    [|discriminate].
  split; [exact (allowed_write_return _ _ _ _ (placed_call _ _ _ Layout) Allowed)|].
  intros base Here.
  pose proof (placed_read_only _ _ _ Layout base Here) as Outside.
  change (forall i, 0 <= i < 8 ->
    Amd64AuditBytes.outside_writes (pointer_bounds (pointer_offsets f) (bounds spec))
      (pointer_view (pointer_offsets f) w) (sp w + base + i)) in Outside.
  fold p in Allowed |- *.
  destruct (Z_le_gt_dec p (sp w + base)) as [Before|After].
  - specialize (Outside 0 ltac:(lia) _ _ Allowed). lia.
  - destruct (Z_le_gt_dec (sp w + base + 8) p) as [Past|Into]; [now right|].
    specialize (Outside (p - (sp w + base)) ltac:(lia) _ _ Allowed). lia.
Qed.
