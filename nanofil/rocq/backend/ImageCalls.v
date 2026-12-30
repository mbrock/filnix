(** The caller needs a function object even when it never copies the
    address. We check the calls in each decoded body and recover the
    import and its lower bound after the loader places the image. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectRuntime ImageEnvironment ImageShift.
From Backend Require Abi Plan.

Definition called T md ins := match ins with
  | Call _ (Global n) _ => match Abi.getter_target (Abi.module_symbols md) n with
    | Plan.GetExternal _ => is_free_name n || foreign_function T n
    | _ => true end
  | _ => true end.
Definition imports_ok T md := forallb (fun it => match it with
  | IFunc f => forallb (fun b => forallb (called T md) (b_insts b)) (fn_blocks f)
  | _ => true end) md.

Lemma imported_before T md n : imports_ok T md = true -> outside_name md n ->
  foreign_function T n = true.
Proof.
  intros All ((f & b & d & args & F & B & I) & _ & _ & Target & _ & Free).
  unfold imports_ok in All. apply forallb_forall with (x:=IFunc f) in All; [|exact F].
  cbn in All. apply forallb_forall with (x:=b) in All; [|exact B].
  apply forallb_forall with (x:=Call d (Global n) args) in All; [|exact I].
  unfold called in All. now rewrite Target,Free in All.
Qed.

Theorem called_import T L i w md n : imports_ok T md = true -> outside_name md n ->
  let W := view_of (relocate L T) i w in
  imported W n = true /\ exists b, function_lower W n = Some b.
Proof.
  intros Checked Outside W. pose proof (imported_before _ _ _ Checked Outside) as Before.
  assert (Shift : functions (relocate L T) = map (shift L) (functions T)).
  { unfold functions. cbn [inventory relocate]. apply filter_map.
    intros r _. unfold shift. cbn. destruct (provider r), (value r); reflexivity. }
  unfold W. cbn [view_of imported function_lower]. unfold foreign_function,lower in *.
  rewrite Shift,named_shift. destruct (named (functions T) n) as [r|]; [|discriminate].
  split; [exact Before|eexists; reflexivity].
Qed.
