(** We identify all the data reads of the pointer
    lookup in the compiled function. The array read
    requires a nonzero [[aux]] pointer. The box read
    also requires the tag at the corresponding offset
    of that array. The primary read always needs
    permission for the full pointer word. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64PointerReadAttemptState Amd64AuditInterface
  Amd64AuditShadowMatch Amd64AuditShadowCalls Amd64AuditShadowExamples.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The three positions

    We run the audit at the typed entry in the complete
    assembly file. The same row test succeeds for both
    paths through the lookup and at the point where they
    join before the primary read. *)

Definition lookup_rows rounds a code entry cx_opt i j k :=
  match cx_opt with
  | Some spec =>
      forallb (checked_shadow_row rounds a code entry (context spec)) [i;j;k] = true /\
      metadata_matches code i ArrayPart = true /\ metadata_matches code j BoxPart = true /\
      nth_error code k = Some (read_instruction AddressPart)
  | None => False
  end.

Theorem lookup_attempts rounds a code entry cx_opt i j k :
  lookup_rows rounds a code entry cx_opt i j k ->
  metadata_call a code entry i ArrayPart /\ metadata_call a code entry j BoxPart /\
  primary_call a code entry k.
Proof.
  destruct cx_opt as [spec|]; [|contradiction].
  intros (Checked & Index & Lower & Read).
  cbn [forallb] in Checked. rewrite !andb_true_iff in Checked.
  destruct Checked as (Array & Box & Word & _).
  split; [exact (checked_metadata_call _ _ _ _ _ _ _ Array Index)|].
  split; [exact (checked_metadata_call _ _ _ _ _ _ _ Box Lower)|].
  exact (checked_primary_call _ _ _ _ _ _ Word Read).
Qed.

Lemma fetch_rows :
  lookup_rows 2 fetch_bounds fetch_file fetch_entry fetch_interface 33 37 42.
Proof. vm_compute. repeat split. Qed.

Theorem fetch_attempts :
  metadata_call fetch_bounds fetch_file fetch_entry 33 ArrayPart /\
  metadata_call fetch_bounds fetch_file fetch_entry 37 BoxPart /\
  primary_call fetch_bounds fetch_file fetch_entry 42.
Proof. exact (lookup_attempts _ _ _ _ _ _ _ _ fetch_rows). Qed.
