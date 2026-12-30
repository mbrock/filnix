(** A program can pass a function pointer to a library without ever
    calling the function itself. Hello does this with close_stdout.
    To find out who supplies the pointer, we look for the [[getter]]
    call that the compiler emitted for the copy. The same check works
    for a pointer to data. *)
From Stdlib Require Import List String Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Layout Amd64Flow Amd64ProcedureLoop Amd64File
  Gimso SelectRuntime SelectCrossEdge FunctionImage ImageViews.
From Backend Require Abi Plan Amd64AuditLines.
Import ListNotations.
Local Open Scope string_scope.

(** Different IR names can print alike. For example, the integer 1
    and the atom named 1 have the same spelling. We accept only atoms
    at the calls and copies that can justify a getter binding. *)
Definition atom n := match n with TAtom _ => true | _ => false end.
Definition check_inst md listing ins := match ins with
  | Call _ (Global n) _ => atom n
  | Let _ P Copy [Global n] => atom n &&
    match Abi.getter_target (Abi.module_symbols md) n with
    | Plan.GetExternal _ => let s := getter_symbol (name_text n) in
      match label_pc listing s with
      | None => if in_dec Amd64AuditLines.line_dec (ins0 "call" [plt s]) listing then true else false
      | Some _ => false end
    | _ => true end
  | _ => true end.
Definition checked md listing := forallb (fun it => match it with
  | IFunc f => forallb (fun b => forallb (check_inst md listing) (b_insts b)) (fn_blocks f)
  | _ => true end) md.

Lemma instruction md listing f b ins : checked md listing = true ->
  In (IFunc f) md -> In b (fn_blocks f) -> In ins (b_insts b) -> check_inst md listing ins = true.
Proof.
  unfold checked. rewrite forallb_forall. intros All F B I. specialize (All _ F).
  cbn beta iota in All. apply (proj1 (forallb_forall _ _) All) in B.
  exact (proj1 (forallb_forall _ _) B _ I).
Qed.

Lemma copied md listing n : checked md listing = true -> value_only_import md n ->
  let s := getter_symbol (name_text n) in atom n = true /\ label_pc listing s = None /\
    In (ins0 "call" [plt s]) listing.
Proof.
  intros Check [(f & b & d & F & B & I) [Get _]] s.
  pose proof (instruction _ _ _ _ _ Check F B I) as Test. unfold check_inst in Test.
  rewrite Get in Test. apply andb_true_iff in Test as [Name Found]. split; [exact Name|].
  fold s in Found. destruct (label_pc listing s); [discriminate|]. split; [reflexivity|].
  destruct (in_dec _ _ _); [assumption|discriminate].
Qed.

Lemma same_name n k : atom n = true -> atom k = true ->
  getter_symbol (name_text n) = getter_symbol (name_text k) -> n = k.
Proof. destruct n,k; try discriminate. cbn. congruence. Qed.

(** Which file supplies the pointer? We can ask the linker about the
    call that fetches it. This proof does not apply if the caller
    defines a local label for the getter or never calls it through
    the procedure linkage table (PLT).

    We tested both cases on Hello. Removing the call to the
    close_stdout getter made the check fail. Keeping the call and
    adding a local label for that getter also made it fail.

    For a library call, [services_at] tells us that the address lies
    outside the image. For a call to another compiled file, it gives
    us the file and line at the address in the caller's symbol table. *)
Theorem values {count} (files : Fin.t count -> file) locate (V : @views count) i :
  services_at files locate V i -> checked (program (files i)) (code (files i)) = true ->
  value_at files locate V i.
Proof.
  intros Services Check n Value x Symbol.
  destruct (copied _ _ _ Check Value) as (Name & Label & Line).
  destruct (Services _ _ Line Label eq_refl) as [Outside|(j & q & k & Eq & Route & Bind)].
  - left. now apply Outside.
  - assert (Other : atom k = true).
    { destruct Bind as [(b & [Direct|[Copy _]] & _)|(g & Copy & _)].
      - destruct Direct as [(f & block & d & args & F & B & I) _]. exact (instruction _ _ _ _ _ Check F B I).
      - exact (proj1 (copied _ _ _ Check Copy)).
      - exact (proj1 (copied _ _ _ Check Copy)). }
    pose proof (same_name n k Name Other Eq) as Same. subst k.
    right. exists j,q. split; [|now split]. destruct Route as (_ & _ & y & Address & Hit).
    rewrite Symbol in Address. now injection Address as <-.
Qed.
