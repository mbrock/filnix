(** Nanofil uses different base registers for different kinds
    of access. We check the contents of the register as well
    as its name. For instance, a stack address in the payload
    register does not grant permission to write a stack slot.

    We classify the address before a load can clobber its own
    base register. A write to the stack also returns its offset
    so that the analysis can update any known words there. *)

From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate Runtime Coverage.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64Flow Amd64Procedure Amd64Access
  Amd64Guarded Amd64NativePolicy Amd64NativeHeader Amd64NativeObject Amd64NativeHeap Amd64AuditWorld
  Amd64AuditState Amd64AuditFacts Amd64AuditGuard
  Amd64AuditClaims Amd64NativeRenew Amd64AuditFindGuard Amd64LoopAttempt
  Amd64AuditSpans Amd64AuditEffect Amd64AuditDecode
  Amd64AuditAccess Amd64AuditRegisters.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Classifying an operand

    We reserve the frame and stack pointers for the caller's
    stack. The thread register can move to the second argument
    register on exit. Header reads use the lower bound. *)

Inductive area := Frame | Thread | Header | Payload.

Definition area_of addr :=
  match address_base addr with
  | RBP | RSP => Frame
  | RDI | RSI => Thread
  | RCX => Header
  | _ => Payload
  end.

Definition alignment_of op :=
  match op with
  | Extended _ _ => 8
  | Exchange z _ _ => operand_size z
  | _ => 1
  end.

Definition allow_frame a d n need : option (option Z) :=
  if (-stack_depth a <=? d) && (0 <? n) then
    match need with
    | Read => if d + n <=? 8 then Some None else None
    | Write => if d + n <=? 0 then Some (Some d) else None
    end
  else None.

Definition allow_thread d n need : bool :=
  match need with
  | Read => (0 <=? d) && (0 <? n) && (d + n <=? 24)
  | Write => (d =? 16) && (n =? 8)
  end.

Definition allow_header k r d n need :=
  match need with
  | Read => known_root (claims k) r && (-16 <=? d) && (0 <? n) && (d + n <=? 0)
  | Write => false
  end.

Definition allow_origin a k area start width need alignment : option (option Z) :=
  let '(Origin r d) := start in
  match area with
  | Frame => if gpr_eqb r RSP then allow_frame a d width need else None
  | Thread =>
      if gpr_eqb r RDI && allow_thread d width need then Some None else None
  | Header =>
      if allow_header k r d width need then Some None else None
  | Payload =>
      if existsb (covers start width need alignment) (claims k) then Some None else None
  end.

Definition check_operand a k op addr n need :=
  match address_origin (words k) addr with
  | Some start => allow_origin a k (area_of addr) start n need (alignment_of op)
  | None => None
  end.

(** ## The physical address

    A caller supplies enough room for both the frame and the
    thread fields. We show that the machine can form these
    addresses without wrapping. An operand in the payload
    also needs permission from an actual input capability. *)

Definition authorized a w area p n need alignment (stack : option Z) :=
  allowed a w p n need /\
  (area = Payload -> admitted_payload a w p n need alignment) /\
  match stack with
  | None => need = Write -> p + n <= sp w - stack_depth a \/ sp w <= p
  | Some d =>
      need = Write /\ -stack_depth a <= d /\ d + n <= 0 /\ p = sp w + d
  end.

Lemma frame_permitted a w d n need alignment stack :
  well_placed a w -> allow_frame a d n need = Some stack ->
  authorized a w Frame (word_of (initial w) (Origin RSP d)) n need alignment stack.
Proof.
  intros Layout Test. unfold allow_frame in Test.
  destruct ((_ <=? _) && (0 <? n)) eqn:Ok; [|discriminate].
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in Ok.
  pose proof (stack_extent _ _ Layout). pose proof (stack_top _ _ Layout).
  change (word_of _ _) with (wrap S64 (sp w + d)).
  destruct need; destruct (d+n <=? _) eqn:Limit; try discriminate.
  all: apply Z.leb_le in Limit; injection Test as <-; rewrite wrap_small by lia.
  all: split; [apply InStack; intros; try discriminate; lia|].
  all: split; [discriminate|].
  - discriminate.
  - repeat split; lia.
Qed.

Lemma thread_permitted a w d n need alignment :
  well_placed a w -> allow_thread d n need = true ->
  authorized a w Thread (word_of (initial w) (Origin RDI d)) n need alignment None.
Proof.
  intros Layout Test. pose proof (thread_top _ _ Layout).
  pose proof (distinct_areas _ _ Layout).
  assert (0 <= thread w) by apply get_reg_range.
  change (word_of _ _) with (wrap S64 (thread w + d)).
  destruct need; cbn [allow_thread] in Test;
    rewrite !andb_true_iff, ?Z.leb_le, ?Z.ltb_lt, ?Z.eqb_eq in Test.
  all: rewrite wrap_small by lia. all: split.
  - apply InThread; try lia. discriminate.
  - split; discriminate.
  - apply InThread; lia.
  - split; [discriminate|]. intros _. lia.
Qed.

Lemma origin_permitted a w k area start width need alignment stack :
  well_placed a w -> Forall (claim_holds a w) (claims k) ->
  allow_origin a k area start width need alignment = Some stack ->
  authorized a w area (word_of (initial w) start) width need alignment stack.
Proof.
  intros Layout Claims Test. destruct start as [r d], area; cbn [allow_origin] in Test.
  - destruct (gpr_eqb r RSP) eqn:Base; [|discriminate].
    apply gpr_eqb_eq in Base as ->. now apply frame_permitted.
  - destruct (gpr_eqb r RDI && _) eqn:Field; [|discriminate].
    rewrite andb_true_iff, gpr_eqb_eq in Field. destruct Field as [-> Field].
    injection Test as <-. now apply thread_permitted.
  - destruct (allow_header k r d width need) eqn:HeaderTest; [|discriminate].
    injection Test as <-. destruct need; [|discriminate].
    cbn [allow_header] in HeaderTest.
    rewrite !andb_true_iff, !Z.leb_le, Z.ltb_lt in HeaderTest.
    destruct HeaderTest as (((Known & Lo) & Positive) & Hi).
    split; [exact (header_allowed _ _ _ _ _ _ Layout Claims Known Lo Positive Hi)|].
    split; discriminate.
  - destruct (existsb _ _) eqn:Found; [|discriminate]. injection Test as <-.
    apply existsb_exists in Found as (c & Member & Check).
    rewrite Forall_forall in Claims.
    pose proof (covers_sound _ _ _ _ _ _ _ Layout (Claims _ Member) Check) as PayloadOk.
    split; [eapply payload_allowed; exact PayloadOk|]. split; [auto|].
    intros _. exact (payload_apart _ _ _ _ _ _ Layout PayloadOk).
Qed.

Theorem operand_permitted a w k v op addr n need stack :
  well_placed a w -> holds_all a w k v ->
  check_operand a k op addr n need = Some stack ->
  authorized a w (area_of addr) (effective_address addr v) n need (alignment_of op) stack.
Proof.
  intros Layout (_ & Known & _ & Claims) Check.
  unfold check_operand in Check.
  destruct (address_origin (words k) addr) as [o|] eqn:Base; [|discriminate].
  rewrite (address_origin_sound _ _ _ _ _ Known Base).
  exact (origin_permitted _ _ _ _ _ _ _ _ _ Layout Claims Check).
Qed.
