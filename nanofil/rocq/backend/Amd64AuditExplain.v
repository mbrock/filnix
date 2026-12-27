(** We explain a rejected native procedure by naming the
    first failing audit check. For a line in a reported
    [[raw-access|raw access]], we also recover its source
    position and the corresponding instruction in the
    compiler's output.

    The caller may have changed the assembly while testing
    the audit. We display its current line separately from
    the line in the original module. If the caller gives
    us the actual compiler output, the two lines agree. *)

From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Layout Amd64LoopGuard Amd64AuditClaims
  Amd64AuditTable Amd64AuditDiagnostic Amd64AuditRun
  Amd64StaticUsesMapped Amd64StaticUsesLookup Amd64StaticUsesReport
  Amd64StaticUsesReasons Amd64StaticUsesReverse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The first rejected check

    We use the audit's candidate table. A line diagnostic
    refers to the place where the checker ran out of evidence.
    An earlier change can be responsible for that loss. *)

Definition audit_diagnostic rounds a code entry cx :=
  diagnose_control code entry starts weaker (audit_transfer a code cx)
    (propose rounds a code entry cx).

Theorem audit_diagnostic_spec rounds a code entry cx :
  audit_diagnostic rounds a code entry cx = None <-> audit rounds a code entry cx = true.
Proof. apply diagnose_control_spec. Qed.

Record diagnostic_context := DiagnosticContext {
  current_text : option string;
  original_site : option (nat * nat * string * nat * nat * string)
}.

Definition diagnostic_at md item code pc :=
  DiagnosticContext (option_map rendered_line (nth_error code pc)) (lookup_source md item pc).

Definition explain_audit md item rounds a code entry cx :=
  match audit_diagnostic rounds a code entry cx with
  | None => None
  | Some issue =>
      let detail :=
        match issue with
        | RejectedLine pc _ => Some (diagnostic_at md item code pc)
        | _ => None
        end in
      Some (issue,detail)
  end.

Theorem explain_audit_spec md item rounds a code entry cx :
  explain_audit md item rounds a code entry cx = None <-> audit rounds a code entry cx = true.
Proof.
  unfold explain_audit. rewrite <- audit_diagnostic_spec.
  destruct (audit_diagnostic _ _ _ _ _); split; congruence.
Qed.

Theorem explain_line md item rounds a code entry cx pc issue detail :
  let table := propose rounds a code entry cx in
  let transfer := audit_transfer a code cx in
  explain_audit md item rounds a code entry cx = Some (RejectedLine pc issue,detail) ->
  audit rounds a code entry cx = false /\
  detail = Some (diagnostic_at md item code pc) /\
  exists pre, nth_error table pc = Some (Some pre) /\
    line_cause code weaker transfer table pc pre issue /\
    forall j state, j < pc -> nth_error table j = Some (Some state) ->
      certified_line code weaker transfer table j state = true.
Proof.
  intros table transfer. unfold explain_audit.
  destruct (audit_diagnostic _ _ _ _ _) as [[| |p reason]|] eqn:Bad; try discriminate.
  intro Found. injection Found as -> -> <-.
  destruct (diagnose_control_explained _ _ _ _ _ _ _ Bad) as [Failed Why].
  exact (conj Failed (conj eq_refl Why)).
Qed.

(** ## The original procedure

    When the module item really emitted the procedure
    under audit, the reverse lookup supplies the actual
    instruction and the check or reuse evidence for its
    enclosing sequence. *)

Theorem diagnostic_source md outputs item code pc ordinal k tag start offset rendered :
  mapped_positions md outputs ->
  nth_error outputs item = Some [code] ->
  original_site (diagnostic_at md item code pc) =
    Some (ordinal,k,tag,start,offset,rendered) ->
  current_text (diagnostic_at md item code pc) = Some rendered /\
  exists f b raw rest q x off need body l,
    raw_at md item ordinal k f b raw rest q x off need /\
    placed_at code start body /\ pc = start + offset /\
    nth_error code pc = Some l /\ nth_error body offset = Some l /\
    rendered = rendered_line l /\
    reported_reason md f code start body b k raw rest q x off need tag.
Proof.
  intros Sites Piece Found.
  destruct (lookup_source_sound _ _ _ _ _ _ _ _ _ _ Sites Found) as
    (f & b & raw & rest & q & x & off & need & code' & body & l &
     At & Piece' & Placed & Position & Line & Inside & Text & Reason).
  rewrite Piece in Piece'. injection Piece' as <-. split.
  - cbn [current_text diagnostic_at]. now rewrite Line, Text.
  - exists f,b,raw,rest,q,x,off,need,body,l.
    exact (conj At (conj Placed (conj Position
      (conj Line (conj Inside (conj Text Reason)))))).
Qed.
