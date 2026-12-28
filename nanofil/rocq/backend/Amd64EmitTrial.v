(** We run the allocated compiler on an unchecked module,
    force its output and test the actual listing against a
    certificate. The listing comes from the forced pieces.
    The input to the checker also includes the function
    signature and the proposed rows.

    A successful test guarantees safety for that listing
    even if the producer is wrong. The compiler theorem
    tells us when the test always succeeds. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout EmitModule Regs Amd64Compiled
  Amd64AuditInterface Amd64AuditSafety Amd64EmitSafety Amd64EmitValidate
  Amd64BufferModule PizlonateEvidenceProof Checks Compile Amd64EmitChoice Amd64StaticUsesLines.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition check_listing (produce : producer) f code :=
  let md := [IFunc f] in
  let sy := module_symbols md in
  match lower_function sy f, function_interface sy f with
  | Some pl, Some it =>
      match allocated_context sy f pl with
      | Some rc => option_map
          (fun rows => check_explanation sy f (Explained code rows))
          (produce md f pl rc code it)
      | None => None
      end
  | _, _ => None
  end.

Definition check_compilation produce mode src :=
  match final_module mode src, compile_allocated_checks mode src with
  | Some [IFunc f], Pieces ps =>
      match force_pieces ps with
      | Some [[code]; []; [_]] => check_listing produce f code
      | _ => None
      end
  | _, _ => None
  end.

Lemma check_listing_sound produce f code :
  check_listing produce f code = Some true ->
  let sy := module_symbols [IFunc f] in
  exists it, function_interface sy f = Some it /\ safe_entry sy f it code.
Proof.
  unfold check_listing.
  destruct (lower_function _ _) as [pl|]; [|discriminate].
  destruct (function_interface _ _) as [it|] eqn:Spec; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|]; [|discriminate].
  destruct (produce _ _ _ _ _ _) as [rows|]; [|discriminate].
  intro Pass. injection Pass as Pass.
  rewrite <- Spec. exact (explanation_sound _ _ _ Pass).
Qed.

Theorem check_compilation_sound produce mode src :
  check_compilation produce mode src = Some true ->
  exists ps f it code tail,
    final_module mode src = Some [IFunc f] /\
    compile_allocated_checks mode src = Pieces ps /\
    force_pieces ps = Some [[code]; []; [tail]] /\
    function_interface (module_symbols [IFunc f]) f = Some it /\
    safe_entry (module_symbols [IFunc f]) f it code.
Proof.
  unfold check_compilation.
  destruct (final_module mode src) as [[|[| | |] [|]]|] eqn:Final; try discriminate.
  destruct (compile_allocated_checks mode src) eqn:Compile; try discriminate.
  destruct (force_pieces _) as [[|[|code [|]] [|[|] [|[|tail [|]] [|]]]]|] eqn:Force;
    try discriminate.
  intro Pass. destruct (check_listing_sound _ _ _ Pass) as (it & Spec & Safe).
  do 5 eexists. split; [reflexivity|]. split; [reflexivity|].
  exact (conj Force (conj Spec Safe)).
Qed.

(** ## The compiler supplies the same code

    The proof of successful compilation connects the
    listing produced during emission to the function
    piece in the final output. That equality lets us
    replay the certificate on the actual compiler result. *)

Lemma listing_checked produce f code rows :
  let md := [IFunc f] in
  emit_explained produce md f = Some (Explained code rows) ->
  check_explanation (module_symbols md) f (Explained code rows) = true ->
  check_listing produce f code = Some true.
Proof.
  intro md. unfold emit_explained, check_listing. fold md.
  destruct (lower_function _ _) as [pl|]; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|]; [|discriminate].
  destruct (item_code_allocated _ _) as [lines|]; [|discriminate].
  destruct (function_interface _ _) as [it|]; [|discriminate].
  destruct (produce _ _ _ _ _ _) as [table|] eqn:Made; [|discriminate].
  intro Actual. injection Actual as E R. subst lines table.
  rewrite Made. cbn [option_map]. intro Pass. now rewrite Pass.
Qed.

Theorem certified_trial produce mode src :
  certified_compilation produce mode src ->
  check_compilation produce mode src = Some true.
Proof.
  intros (_ & f & it & code & Final & _ & Comp & _ & Force & _ & _ & rows & Made & Pass).
  unfold check_compilation. rewrite Final, Comp, Force.
  exact (listing_checked _ _ _ _ Made Pass).
Qed.
