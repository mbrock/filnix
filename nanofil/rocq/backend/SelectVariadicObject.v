(** A variadic function has a public adapter and a private body.
    The adapter calls through a word in read-only data. We locate
    that word in the emitted file and identify the symbol it holds. *)

From Stdlib Require Import List String ZArith.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Plan Layout EmitObject Emit Regs Amd64Procedure
  Amd64Survives Amd64Compiled Amd64AuditCompiler Amd64EmitListing
  SelectTerms SelectDriver SelectReport.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Object.
Context (os : list (list (list line))) (md : Syntax.module) (x : plan_item).
Let pl := lowered x.
Let name := cx_name (rc_cx (context x)).
Let generic := impl_symbol 0 name.
Let body := (generic ++ ".body")%string.

(** The linker must know which function to call. The public signature
    is zero, so the compiler also emits a word that names the actual
    implementation. We locate that word in the assembly. *)
Lemma body_word need ws res :
  force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  pl_object pl = GenericOnly need ws res ->
  exists before after, output_lines os = before ++ variadic_adapter generic body need ws res ++
    [Dir (DSection SDataRelRo); p2align4] ++ function_object_data (function_object_symbol name) None generic 0 ++
    [label body; quad_sym (impl_symbol (pl_sig pl) name)] ++ after.
Proof.
  intros Built Member Kind.
  destruct (proj1 (tail_listing os md x Built Member)) as [post File].
  unfold allocated_tail in File. cbn zeta in File.
  assert (Object : pl_object (entry_plan (fn x) (lowered x)) = GenericOnly need ws res).
  { unfold entry_plan,share_param_lowers. destruct (shared_flights _); exact Kind. }
  assert (Sig : pl_sig (entry_plan (fn x) (lowered x)) = pl_sig pl).
  { unfold entry_plan,share_param_lowers. destruct (shared_flights _); reflexivity. }
  unfold function_object_lines in File. rewrite Object,Sig in File.
  unfold variadic_object in File. cbn zeta in File. rewrite <- !app_assoc in File.
  rewrite File. repeat first [solve [eexists; eexists; reflexivity] | rewrite app_assoc].
Qed.

Lemma body_permission rt p need ws res :
  force_pieces (module_code_allocated md) = Some os -> In x (items md) ->
  pl_object pl = GenericOnly need ws res -> linked_word rt body 0 = Some p ->
  body_read rt (output_lines os) p 8 Read.
Proof.
  intros Built Member Kind Link.
  destruct (body_word _ _ _ Built Member Kind) as (before & after & File).
  split; [reflexivity|]. split; [reflexivity|].
  exists name,(pl_sig pl),(before ++ variadic_adapter generic body need ws res),after.
  split; [exact Link|]. now rewrite File, <- app_assoc.
Qed.
End Object.
