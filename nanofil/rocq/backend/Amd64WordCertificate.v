(** We connect the general producer to the contract
    for a certifying compiler. A client can discard
    the proposed calling convention and check just
    the lines and the table against the source
    interface. The memory guarantee then applies
    even when the producer is untrusted. *)

From Stdlib Require Import List.
From Nanofil Require Import Syntax Validate.
From Backend Require Import Abi Regs Amd64AuditInterface Amd64AuditSafety
  Amd64AuditArrival Amd64EmitSafety Amd64EmitValidate Amd64EmitListing
  Amd64WordSubset Amd64WordCompiler Amd64WordRecognize Amd64WordProduce
  Amd64WordTotal Amd64WordPieces.

(** ## Checking incoming edges

    A check may end a block, with a label between
    the check and its first use. The checker can
    establish the new permission as it enters
    that label. It also accepts tables that never
    need this rule. *)

Lemma arrival_certifies family produce :
  certifies family produce -> certifies_by arrival_table family produce.
Proof.
  intros Old md Valid All f Fn sy.
  destruct (Old md Valid All f Fn) as (pl & rc & code & spec & rows & Plan & Context &
    Emit & Item & Interface & Proposed & Pass).
  exists pl,rc,code,spec,rows.
  split; [exact Plan|]. split; [exact Context|]. split; [exact Emit|].
  split; [exact Item|]. split; [exact Interface|]. split; [exact Proposed|].
  now apply ordinary_arrival.
Qed.

Definition produce_words : producer := fun md f pl rc _ _ => certify md f pl rc.

Theorem words_certified : certifies_by arrival_table encodable_module produce_words.
Proof.
  intros md Valid All f Fn sy.
  destruct (all_words_safe _ Valid All f Fn) as (code & spec & Item & _).
  destruct (ordinary_checked _ _ _ _ Valid Fn (proj1 (encodable_member _ _ All Fn)) Item)
    as (pl & rc & it & rows & Plan & Context & Emit & Interface & Proposed & Pass).
  exists pl,rc,code,it,rows.
  split; [exact Plan|]. split; [exact Context|]. split; [exact Emit|].
  split; [exact Item|]. split; [exact Interface|]. exact (conj Proposed Pass).
Qed.

(** ## Receiving a certificate

    We obtain the bounds and public entry from the
    function. Checking the received lines and rows
    needs no knowledge of the proposed allocation,
    the source instruction set or the identity of
    the sender. *)

Definition verify_words sy f code rows :=
  check_explanation_by arrival_table sy f (Explained code rows).

Theorem verify_words_sound sy f code rows :
  verify_words sy f code rows = true ->
  exists spec, function_interface sy f = Some spec /\ safe_entry sy f spec code.
Proof.
  exact (explanation_sound_by _ sy f (Explained code rows) arrival_table_sound).
Qed.

Theorem words_verified md f sy :
  valid md = Some true -> In (IFunc f) md -> encodable_function f ->
  exists e, explain md sy f = Some e /\
    item_code_allocated sy (IFunc f) = Some (listing e) /\
    verify_words sy f (listing e) (certificate e) = true.
Proof.
  intros Valid Fn Shape. destruct (validated_words_safe _ _ sy Valid Fn Shape)
    as (e & Made & Item & Spec & Pass & _).
  exists e. split; [exact Made|]. split; [exact Item|].
  unfold verify_words, check_explanation_by. rewrite Spec. exact Pass.
Qed.
