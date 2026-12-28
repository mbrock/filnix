(** We explain why the audit could reject a decoded
    transfer. The instruction may violate the calling
    convention, the analysis may have lost the origin
    of the address, or the available facts may fail to
    cover the requested access.

    For a payload access we give the address as a
    displacement from an input register. We also return
    the claims available at this visit to the checker,
    so the reader can compare the requested range with
    the ranges established by each earlier [[check]]. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Step Amd64AuditDecode
  Amd64AuditState Amd64AuditWorld Amd64AuditClaims Amd64AuditRegisters
  Amd64AuditAccess Amd64AuditSpans Amd64AuditEffect Amd64AuditPermit
  Amd64AuditCheck Amd64AuditDirect Amd64AuditRun Amd64AuditDiagnostic Amd64AuditExplain.
Import ListNotations.
Local Open Scope list_scope.

(** ## The requested access

    Each area of memory has its own policy. A stack
    access has to fit in the reserved frame, a header
    read needs a known root, and an ordinary data access
    needs a suitable span. *)

Inductive refusal :=
| WrongConvention (op : opcode)
| UnprovedIndex (a : address) (index : gpr)
| LostOrigin (kind : area) (addr : address) (width : Z) (need : rights)
| OutsideFrame (start : origin) (width : Z) (need : rights) (depth : Z)
| OutsideThread (start : origin) (width : Z) (need : rights)
| UnprovedHeader (start : origin) (width : Z) (need : rights) (known : bool)
| NoCoveringSpan (start : origin) (width : Z) (need : rights)
    (alignment : Z) (available : list claim).

Definition refusal_at a k kind start width need alignment :=
  match kind with
  | Frame => OutsideFrame start width need (stack_depth a)
  | Thread => OutsideThread start width need
  | Header =>
      let '(Origin r _) := start in
      UnprovedHeader start width need (known_root (claims k) r)
  | Payload => NoCoveringSpan start width need alignment (claims k)
  end.

Definition explain_permission a k op : option refusal :=
  if convention k op then
    match touches op with
    | IndexedRead a index | IndexedWrite a index => Some (UnprovedIndex a index)
    | Operand addr width need =>
        let kind := area_of addr in
        let al := alignment_of op in
        match address_origin (words k) addr with
        | None => Some (LostOrigin kind addr width need)
        | Some start =>
            match allow_origin a k kind start width need al with
            | None => Some (refusal_at a k kind start width need al)
            | Some _ => None
            end
        end
    | _ => None
    end
  else Some (WrongConvention op).

Lemma permission_explained a k op :
  explain_permission a k op = None <-> exists stack, permission a k op = Some stack.
Proof.
  unfold explain_permission, permission, check_operand.
  destruct (convention k op); [|split; [discriminate|intros (? & Bad); discriminate]].
  destruct (touches op) as [|addr width need| | |]; try solve [split; auto; eauto].
  2,3: split; [discriminate|intros (? & Bad); discriminate].
  destruct (address_origin _ _) as [start|]; [|split; [discriminate|intros (? & Bad); discriminate]].
  destruct (allow_origin _ _ _ _ _ _ _); [split; eauto|].
  split; [discriminate|intros (? & Bad); discriminate].
Qed.

Definition explain_check a code pc cx k op :=
  if immediate_permission a code pc cx k op then None
  else explain_permission a k op.

Lemma check_explained a code pc cx k op :
  explain_check a code pc cx k op = None <->
  exists stack, check_permission a code pc cx k op = Some stack.
Proof.
  unfold explain_check, check_permission.
  destruct (immediate_permission _ _ _ _ _ _).
  - destruct (permission _ _ _); split; eauto.
  - rewrite permission_explained.
    destruct (permission _ _ _); reflexivity.
Qed.

(** Neither a single claim nor the combination of bounds
    and write permission covers this payload operand. *)
Lemma no_covering_span a k op start width need al available :
  explain_permission a k op = Some (NoCoveringSpan start width need al available) ->
  exists addr,
    touches op = Operand addr width need /\ area_of addr = Payload /\
    address_origin (words k) addr = Some start /\
    al = alignment_of op /\ available = claims k /\
    spans_allow start width need al available = false /\
    forall c, In c available -> covers start width need al c = false.
Proof.
  unfold explain_permission. destruct (convention k op); [|discriminate].
  destruct (touches op) as [|addr n r| | |] eqn:Touch; try discriminate.
  destruct (address_origin _ _) as [[reg d]|] eqn:OriginAt; [|discriminate].
  destruct (allow_origin _ _ _ _ _ _ _) eqn:Allow; [discriminate|].
  destruct (area_of addr) eqn:Area; try discriminate.
  intro Reason. injection Reason as <- <- <- <- <-. exists addr.
  split; [reflexivity|]. split; [exact Area|]. split; [exact OriginAt|].
  split; [reflexivity|]. split; [reflexivity|].
  cbn [allow_origin] in Allow.
  destruct (spans_allow _ _ _ _ _) eqn:Any in Allow; [discriminate|].
  split; [exact Any|].
  intros c Member. apply Bool.not_true_is_false. intro Covered.
  assert (SomeClaim : existsb (covers (Origin reg d) n r (alignment_of op)) (claims k) = true).
  { apply existsb_exists. exists c. auto. }
  apply direct_span in SomeClaim. congruence.
Qed.

(** ## The transfer at the reported line

    We read its abstract state from the candidate table,
    learn any new facts supplied by the preceding guard,
    and explain the permission check on that state. *)

Definition explain_at a code cx table pc :=
  match nth_error table pc, nth_error code pc with
  | Some (Some pre),Some l =>
      match audit_decode l with
      | Some op => explain_permission a (learn a code pc cx pre) op
      | None => None
      end
  | _,_ => None
  end.

Definition audit_refusal rounds a code entry cx :=
  let table := propose rounds a code entry cx in
  match diagnose_control code entry starts weaker (audit_transfer a code cx) table with
  | Some (RejectedLine pc RejectedTransfer) =>
      option_map (fun why => (pc,why)) (explain_at a code cx table pc)
  | _ => None
  end.

Theorem refusal_complete rounds a code entry cx pc :
  audit_diagnostic rounds a code entry cx = Some (RejectedLine pc RejectedTransfer) ->
  exists why, audit_refusal rounds a code entry cx = Some (pc,why).
Proof.
  intro Found. unfold audit_refusal. unfold audit_diagnostic in Found. rewrite Found.
  destruct (diagnose_first_line _ _ _ _ _ _ _ _ Found) as (pre & Slot & Issue & _).
  destruct (line_explained _ _ _ _ _ _ _ Issue) as (l & op & At & Decoded & Failed).
  unfold explain_at. rewrite Slot, At, Decoded. unfold audit_transfer, check_permission in Failed.
  destruct (explain_permission _ _ _) as [why|] eqn:Decision.
  - exists why. reflexivity.
  - apply permission_explained in Decision as (stack & Permit).
    rewrite Permit in Failed. discriminate.
Qed.

Theorem refusal_sound rounds a code entry cx pc why :
  let table := propose rounds a code entry cx in
  audit_refusal rounds a code entry cx = Some (pc,why) ->
  audit_diagnostic rounds a code entry cx = Some (RejectedLine pc RejectedTransfer) /\
  exists pre l op,
    nth_error table pc = Some (Some pre) /\ nth_error code pc = Some l /\
    audit_decode l = Some op /\
    explain_permission a (learn a code pc cx pre) op = Some why /\
    permission a (learn a code pc cx pre) op = None.
Proof.
  intro table. unfold audit_refusal, audit_diagnostic. fold table.
  destruct (diagnose_control _ _ _ _ _ _) as [[| |p []]|] eqn:Issue; try discriminate.
  unfold explain_at. destruct (nth_error table p) as [[pre|]|] eqn:Slot; try discriminate.
  destruct (nth_error code p) as [l|] eqn:At; [|discriminate].
  destruct (audit_decode l) as [op|] eqn:Decoded; [|discriminate].
  destruct (explain_permission _ _ _) as [reason|] eqn:Explanation; [|discriminate].
  intro Found. injection Found as -> ->. split; [reflexivity|].
  exists pre,l,op. split; [exact Slot|]. split; [exact At|].
  split; [exact Decoded|]. split; [exact Explanation|].
  destruct (permission _ _ _) as [stack|] eqn:Decision; [|reflexivity].
  pose proof (proj2 (permission_explained _ _ _) (ex_intro _ stack Decision)) as Passed.
  congruence.
Qed.
