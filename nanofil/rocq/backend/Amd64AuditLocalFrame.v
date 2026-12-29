(** Some instructions use a scratch register to reach a
    local object. For every such access inside the frame
    we recover a declaration in the final IR and an earlier
    initialization of each byte. If the access writes, it
    leaves the caller's return address, the saved registers,
    the [[root]] slots and the other local objects intact.

    We locate the frame from the stack pointer on entry.
    The result applies even if the instruction now uses a
    different frame pointer or only part of the stack is
    mapped. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64Flow Amd64Procedure Amd64LoopAttempt
  Amd64NativeReuseSetup Amd64LocalAccess Amd64LocalAccessLayout
  Amd64LocalAccessSeparate Amd64LocalAccessPreserve Amd64AuditWorld
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditEffect Amd64AuditEffectProof
  Amd64AuditPermit Amd64AuditCheck Amd64AuditInterface Amd64AuditSafety Amd64AuditLocal
  Amd64AuditLocalInit Amd64AuditLocalRun Amd64AuditLocalCompiler
  Amd64AuditLocalSource.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The rest of the frame

    The stack pointer on entry points to the return
    address. The prologue reserves the next word below it
    for the old frame pointer. The compiler measures the
    remaining offsets downwards from that word. *)

Definition frame_word w depth := sp w - 8 - depth.

Record kept_frame em id obj area w before after : Prop := {
  kept_outside : forall x,
    x < local_base w obj area \/ local_base w obj area + ls_size obj <= x ->
    bytes after x = bytes before x;
  kept_return : same_word before after (sp w);
  kept_frame_pointer : same_word before after (sp w - 8);
  kept_saves : forall r depth, In (r,depth) (saved_registers em) ->
    same_word before after (frame_word w depth);
  kept_slots : forall key depth, slot (reuse_context em) key = Some depth ->
    same_word before after (frame_word w depth);
  kept_link : same_word before after (frame_word w (cx_base (reuse_context em)));
  kept_origin : same_word before after (frame_word w (cx_base (reuse_context em) - 8));
  kept_aux : same_word before after (frame_word w (ls_aux obj));
  kept_peer : forall other, area <> other -> forall x,
    local_base w obj other <= x < local_base w obj other + ls_size obj ->
    bytes after x = bytes before x;
  kept_others : forall id' other,
    nm_find id' (cx_locals (reuse_context em)) = Some other -> id' <> id ->
    forall x, frame_word w (ls_aux other) <= x < frame_word w (local_top other) ->
    bytes after x = bytes before x
}.

Lemma frame_apart em id obj area w before after :
  isolated_layout em -> nm_find id (cx_locals (reuse_context em)) = Some obj ->
  (forall x, x < local_base w obj area \/ local_base w obj area + ls_size obj <= x ->
     bytes after x = bytes before x) ->
  kept_frame em id obj area w before after.
Proof.
  intros (_ & _ & Locals & Saves) Found Outside.
  destruct (Locals id obj Found) as (Bounds & Slots & Others).
  unfold local_bounds, eight in Bounds.
  assert (Range :
    frame_word w (ls_aux obj) + 8 <= local_base w obj area /\
    local_base w obj area + ls_size obj <= frame_word w (local_top obj)).
  { destruct area; unfold frame_word, local_top, local_base; cbn [local_depth]; unfold eight; lia. }
  assert (Keep : forall depth, depth <= local_top obj \/ ls_aux obj <= depth ->
      same_word before after (frame_word w depth)).
  { intros depth Apart. apply read_at_agree. intros j Width.
    change (0 <= j < 8) in Width. apply Outside. unfold frame_word in *. lia. }
  assert (Top : 0 <= local_top obj) by (unfold local_top; lia).
  constructor.
  - exact Outside.
  - replace (sp w) with (frame_word w (-8)) by (unfold frame_word; lia). apply Keep; lia.
  - replace (sp w - 8) with (frame_word w 0) by (unfold frame_word; lia). apply Keep; lia.
  - intros r depth Here. specialize (Saves _ _ _ _ Found Here). apply Keep; lia.
  - intros key depth Here. specialize (Slots _ _ Here).
    unfold separate_slot in Slots. apply Keep; lia.
  - apply Keep; lia.
  - apply Keep; lia.
  - apply Keep; lia.
  - intros other Different x At. apply Outside.
    destruct area, other; try contradiction;
      unfold local_base in *; cbn [local_depth] in *; unfold eight in *; lia.
  - intros id' other Here Different x At. apply Outside.
    specialize (Others id' other Here Different).
    unfold separate_objects, frame_word in *. lia.
Qed.

Lemma local_store_keeps_frame md sy f a w n al em id obj area offset addr v t op :
  Validate.valid md = Some true -> In (IFunc f) md ->
  declared_local sy f a w (effective_address addr v) n al em id obj area offset ->
  touches op = Operand addr n Write -> instruction_effect v t op ->
  kept_frame em id obj area w v t.
Proof.
  intros Valid Here ((pl & Lower & Emit & _) & Found & _ & At & Lo & _ & Hi & _)
    Touch Effect.
  apply frame_apart; [exact (selected_local_layout _ _ _ _ _ Valid Here Lower Emit)|exact Found|].
  unfold instruction_effect in Effect. rewrite Touch in Effect.
  destruct Effect as (_ & _ & Outside). intros x Other. apply Outside. lia.
Qed.

(** ## At the point of access

    A caller's argument cannot authorize a transfer within
    this frame because the caller's objects are disjoint
    from it. The local checker must therefore have found
    both an object and its initialization on this path. *)

Theorem audited_frame_operand md sy f spec rounds code w rt hs tick pc v
    name suffix args op addr n need :
  Validate.valid md = Some true -> In (IFunc f) md ->
  function_interface sy f = Some spec ->
  audit_locals rounds (bounds spec) code (symbol spec) (context spec) = true ->
  well_placed (bounds spec) w -> poll_contract (bounds spec) w rt ->
  reporter_contract (bounds spec) w rt ->
  arrives rt hs (symbol spec) code (initial w) tick pc v ->
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  touches op = Operand addr n need -> area_of addr = Payload ->
  let p := effective_address addr v in
  sp w - stack_depth (bounds spec) <= p < sp w + 8 ->
  initialized_range rt hs (symbol spec) code w tick p n /\
  exists em id obj area offset,
    declared_local sy f (bounds spec) w p n (alignment_of op) em id obj area offset /\
    forall act t, need = Write ->
      procedure_step rt (hs tick pc) (Ins name suffix args) v = Some (act,t) ->
      kept_frame em id obj area w v t.
Proof.
  intros Valid Here Interface Checked Layout Poll Handler Seen At Decode Touch Scratch p Range.
  destruct (local_attempt _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout Poll Handler Checked Seen At)
    as (pre & op' & post & _ & Known & _ & Reason).
  rewrite Decode in Known. injection Known as <-.
  destruct (local_permissions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Interface Reason Touch)
    as (_ & Either).
  destruct (Either Scratch) as [(root & reg & _ & Root & Found & Lo & Hi & _)|[Grant Init]].
  - pose proof (root_address _ _ _ Layout Root). pose proof (frames_apart _ _ Layout _ _ Found).
    pose proof (operand_positive _ _ _ _ Touch). unfold p in *. lia.
  - split; [exact Init|].
    destruct (local_grant_source _ _ _ _ _ _ _ Grant) as (em & id & obj & area & offset & Decl).
    exists em,id,obj,area,offset. split; [exact Decl|].
    intros act t -> Step. rewrite (audit_decode_sound rt _ _ _ _ Decode) in Step.
    exact (local_store_keeps_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Valid Here Decl Touch (audit_effect _ _ _ _ _ _ Step)).
Qed.
