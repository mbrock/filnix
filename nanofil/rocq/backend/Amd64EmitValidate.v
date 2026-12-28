(** The compiler can return a listing together with an
    explanation of its memory accesses. The checker reads
    the calling convention from the input function. Its
    safety theorem holds even when somebody else supplies
    both the listing and the table. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Machine Amd64AuditClaims
  Amd64AuditABIRun Amd64AuditInterface Amd64AuditSafety
  Amd64StaticUsesLines Amd64EmitSafety.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition producer := Syntax.module -> func -> plan -> rctx -> list line ->
  interface -> option (list (option knowledge)).

Record explanation := Explained {
  listing : list line;
  proposed : list (option knowledge)
}.

Definition emit_explained (produce : producer) md f :=
  let sy := module_symbols md in
  match lower_function sy f with
  | Some pl =>
      match allocated_context sy f pl, item_code_allocated sy (IFunc f), function_interface sy f with
      | Some rc, Some code, Some it =>
          option_map (Explained code) (produce md f pl rc code it)
      | _,_,_ => None
      end
  | None => None
  end.

Definition check_explanation_by (check : table_checker) sy f out :=
  match function_interface sy f with
  | Some it => check (bounds it) (listing out) (symbol it) (context it) (proposed out)
  | None => false
  end.

Theorem explanation_sound_by check sy f out :
  checker_sound check ->
  check_explanation_by check sy f out = true ->
  exists it, function_interface sy f = Some it /\ safe_entry sy f it (listing out).
Proof.
  intro Sound. unfold check_explanation_by. destruct (function_interface sy f) as [it|] eqn:Spec;
    [|discriminate].
  intro Accepted. exists it. split; [reflexivity|].
  exact (entry_permissions _ _ _ _ Spec (Sound _ _ _ _ _ Accepted)).
Qed.

(** ## Producers that always succeed

    A producer can be useful on individual functions
    before we know which inputs it handles. Proving
    that it works for an IR family gives us successful
    emission and acceptance for every valid member. *)

Theorem explained_total_by check family produce :
  certifies_by check family produce ->
  forall md, valid md = Some true -> family md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  exists out,
    emit_explained produce md f = Some out /\
    item_code_allocated sy (IFunc f) = Some (listing out) /\
    check_explanation_by check sy f out = true.
Proof.
  intros Certified md Valid Shape f Member sy.
  destruct (Certified md Valid Shape f Member)
    as (pl & rc & code & it & table & Plan & Context & _ & Item & Spec & Rows & Checked).
  exists (Explained code table). split.
  - unfold emit_explained. now rewrite Plan, Context, Item, Spec, Rows.
  - split; [exact Item|]. unfold check_explanation_by, sy. rewrite Spec. exact Checked.
Qed.

(** We recover the ordinary ABI checker by
    specialization. The calling convention always
    comes from the source function. *)
Definition check_explanation := check_explanation_by abi_table.

Theorem explanation_sound sy f out :
  check_explanation sy f out = true ->
  exists it, function_interface sy f = Some it /\ safe_entry sy f it (listing out).
Proof.
  exact (explanation_sound_by _ sy f out abi_table_sound).
Qed.

Theorem explained_total family produce :
  certifies family produce ->
  forall md, valid md = Some true -> family md ->
  forall f, In (IFunc f) md ->
  let sy := module_symbols md in
  exists out,
    emit_explained produce md f = Some out /\
    item_code_allocated sy (IFunc f) = Some (listing out) /\
    check_explanation sy f out = true.
Proof.
  exact (explained_total_by _ family produce).
Qed.
