(** A change of file must start with a call. The processor can
    recognise a call by its name even before it decodes the operands. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Backend Require Import Asm Amd64Machine Amd64File Amd64AuditDecode SelectCrossEdge FunctionImage ImagePolicy.
Import ListNotations.
Local Open Scope string_scope.

Lemma indirect op suf args a : extra_decode (Ins op suf args) = Some (Indirect a) -> op = "call".
Proof.
  intro Dec. unfold extra_decode in Dec.
  repeat first [reflexivity | discriminate Dec |
    match type of Dec with
    | option_map _ ?v = Some _ => destruct v
    | decode_cl _ _ _ _ = Some _ => unfold decode_cl in Dec
    | (match ?x with _ => _ end) = Some _ => destruct x
    end].
Qed.

Lemma ordinary {count} (files : Fin.t count -> file) locate relocate i op suf args u :
  op <> "call" -> leaves files locate relocate i (Ins op suf args) u = false.
Proof.
  intro Other. unfold leaves,foreign,destination,file_decode.
  assert (Plain : helper_form (Ins op suf args) = Ins op suf args).
  { unfold helper_form. repeat first [reflexivity | contradiction Other; reflexivity |
      match goal with |- (match ?x with _ => _ end) = _ => destruct x end]. }
  assert (Silent : outside_call files locate relocate i (Ins op suf args) = None).
  { unfold outside_call. rewrite Plain. repeat first [reflexivity | contradiction Other; reflexivity |
      match goal with |- (match ?x with _ => _ end) = _ => destruct x end]. }
  rewrite Silent,Plain.
  assert (No : (match Ins op suf args with
    | Ins "call" None [OPlt (LSym name)] =>
        match relocate i name with Some x => lookup files locate i x | None => None end
    | _ => None end) = None).
  { repeat first [reflexivity | contradiction Other; reflexivity |
      match goal with |- (match ?x with _ => _ end) = _ => destruct x end]. }
  rewrite No. destruct (local_call _ _); [reflexivity|].
  destruct (extra_decode _) as [o|] eqn:Dec.
  - destruct o; try reflexivity. exfalso. apply Other. eapply indirect. exact Dec.
  - destruct (audit_decode _); reflexivity.
Qed.
