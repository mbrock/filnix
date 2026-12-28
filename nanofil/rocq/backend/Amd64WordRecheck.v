(** We can run the control checker on the actual
    output pieces using tables from the compiler.
    This is useful for testing a change to the
    emitter. We show that the extra check always
    passes in the domain of the compiler theorem. *)

From Stdlib Require Import List Bool.
From Nanofil Require Import Syntax Validate.
From Backend Require Import Asm Abi Regs Amd64Compiled Amd64Labels
  Amd64AuditInterface Amd64AuditArrival Amd64AuditPiece Amd64AuditSafety
  Amd64AuditCompiler Amd64AuditModule Amd64EmitValidate
  Amd64WordProduce Amd64WordCertificate Amd64WordModule
  Amd64WordTotal Amd64WordPieces Amd64WordFile Amd64WordPipeline.
Import ListNotations.
Local Open Scope list_scope.

(** ## Checking the submitted code

    We take only the rows from the producer.
    The client supplies the code and the calling
    convention comes from the source function.
    This lets us check a different listing with
    the same rows. *)

Definition recheck_item md sy it piece :=
  match it with
  | IFunc f =>
      match piece, explain md sy f with
      | [code], Some e => verify_words sy f code (certificate e)
      | _,_ => false
      end
  | _ => true
  end.

Fixpoint recheck_from md sy items outputs :=
  match items with
  | [] => true
  | it :: rest => recheck_item md sy it (hd [] outputs) &&
      recheck_from md sy rest (tl outputs)
  end.

Definition recheck_file md outputs := recheck_from md (module_symbols md) md outputs.

Definition checked_at md sy outputs index f :=
  exists code spec e,
    nth_error outputs index = Some [code] /\
    function_interface sy f = Some spec /\
    explain md sy f = Some e /\
    arrival_table (bounds spec) code (symbol spec) (context spec) (certificate e) = true.

Lemma recheck_first md sy it outputs :
  recheck_item md sy it (hd [] outputs) = true <->
  forall f, it = IFunc f -> checked_at md sy outputs 0 f.
Proof.
  destruct it as [f| | |]; try solve [split; [intros _ f Eq; discriminate|reflexivity]].
  split.
  - destruct outputs as [|[|code [|l more]] rest]; try discriminate.
    cbn [hd recheck_item]. destruct (explain md sy f) as [e|] eqn:Produced; [|discriminate].
    unfold verify_words, check_explanation_by.
    destruct (function_interface sy f) as [spec|] eqn:Spec; [|discriminate].
    intros Check g Eq. injection Eq as <-. exists code,spec,e.
    split; [reflexivity|]. exact (conj Spec (conj Produced Check)).
  - intro Good. destruct (Good f eq_refl) as (code & spec & e & At & Spec & Produced & Check).
    destruct outputs; [discriminate|]. injection At as ->.
    cbn [hd recheck_item]. rewrite Produced. unfold verify_words, check_explanation_by.
    rewrite Spec. exact Check.
Qed.

Lemma recheck_from_spec md sy items outputs :
  recheck_from md sy items outputs = true <->
  forall index f, nth_error items index = Some (IFunc f) -> checked_at md sy outputs index f.
Proof.
  revert outputs. induction items as [|it rest IH]; intro outputs.
  - split; [intros _ index f; rewrite nth_error_nil; discriminate|reflexivity].
  - cbn [recheck_from]. rewrite andb_true_iff, recheck_first, IH.
    split.
    + intros [Now Later] [|index] f At.
      * apply Now. now injection At.
      * specialize (Later _ _ At). destruct outputs; [|exact Later].
        destruct Later as (code & spec & e & AtNil & _). rewrite nth_error_nil in AtNil. discriminate.
    + intro Each. split.
      * intros f ->. apply Each. reflexivity.
      * intros index f At. specialize (Each (S index) f At).
        destruct outputs; [|exact Each]. destruct Each as (code & spec & e & Nil & _).
        discriminate.
Qed.


(** ## Two routes to the memory guarantee

    The independent route allows an arbitrary
    listing and checks that all its symbolic labels
    are distinct. For ordinary compiler output in
    the proven subset, every table passes by
    construction. *)

Theorem rechecked_file_safe md outputs :
  recheck_file md outputs = true -> unique_labels (output_lines outputs) = true ->
  file_safety md outputs.
Proof.
  unfold recheck_file. rewrite recheck_from_spec. intros All Unique f Member sy.
  destruct (In_nth_error _ _ Member) as (index & Fn).
  destruct (All _ _ Fn) as (code & spec & e & At & Spec & _ & Pass).
  exists spec. split; [exact Spec|].
  pose proof (output_slice _ _ _ At) as Lines. rewrite Lines in Unique |- *.
  apply (entry_permissions _ _ _ _ Spec).
  eapply piece_abi.
  - eapply separate_piece_confined; [exact (unique_separation _ _ _ Unique)|exact Pass].
  - exact (arrival_table_sound _ _ _ _ _ Pass).
Qed.

Theorem recheck_total md outputs :
  valid md = Some true -> encodable_module md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  recheck_file md outputs = true.
Proof.
  intros Valid All Built. unfold recheck_file. apply recheck_from_spec.
  intros index f Fn. destruct (emitted_explanation _ _ _ _ Valid Built Fn
    (proj1 (encodable_member _ _ All (nth_error_In _ _ Fn))))
    as (e & (Produced & At & Spec & Pass) & _).
  exists (listing e),(convention e),e.
  exact (conj At (conj Spec (conj Produced Pass))).
Qed.
