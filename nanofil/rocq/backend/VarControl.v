(** The loader can fill in the adapter address and still leave its
    body slot empty. The same call and the same compiled image satisfy
    the local link contract when the loader fills in that slot too. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Machine Amd64Flow Amd64File Amd64Procedure
  Amd64ProcedureLoop SelectTerms SelectRuntime SelectCrossEdge FunctionImage SelectDriver ImageViews
  Amd64Compiled Regs Amd64Step SelectImport VarImage.
From Backend Require SelectDynamicForm ImageWords ObjectWords.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition long x := match action x with
  | Instruction _ _ _ op => match SelectDynamicForm.decode op with
    | Some (_,_,_,_,args,_,_,_,_) => Nat.eqb (List.length args) 1
    | _ => false end
  | _ => false end.
Lemma selected value : exists os x,
  ImageWords.checked raw loc (V value) providers (fun _ => false) T (arm value) i os x /\ long x = true.
Proof.
  assert (Test : match force_pieces (module_code_allocated md) with
    | Some os => existsb (fun x => arm value i os x && long x) (items md) | _ => false end = true).
  { change (match force_pieces (module_code_allocated md) with
    | Some os => existsb (fun x => arm 0 i os x && long x) (items md) | _ => false end = true).
    vm_compute. reflexivity. }
  destruct (force_pieces _) as [os|] eqn:Build; [|discriminate].
  apply existsb_exists in Test as (x & Member & Test). apply andb_true_iff in Test as [On Long].
  exists os,x. exact (conj (conj Build (conj Member (conj On On))) Long).
Qed.
Lemma links value : loaded value -> dynamic_links (W value) md (addr (raw i)) (env (raw i)).
Proof.
  intros [Headers Bodies] Need. destruct (selected value) as (os & x & Check & Long).
  assert (Read : generic_header (W value) base dst).
  { apply (Headers i os x Check base None dst 0).
    exists i,n,f,(impl_symbol 0 (name_text n)),q. vm_compute. repeat split. }
  unfold long in Long. destruct (action x) eqn:Act; try discriminate.
  match type of Long with context [SelectDynamicForm.decode ?op] =>
    destruct (SelectDynamicForm.decode op) as [[[[[[[[[idx out] p] sig] args] size] cells] need] results]|] eqn:Dec end; [|discriminate].
  apply Nat.eqb_eq in Long.
  pose proof (Bodies i os x Check _ _ _ _ _ _ _ _ _ _ _ _ _ n base f Act Dec eq_refl eq_refl eq_refl eq_refl
    ltac:(rewrite Long; vm_compute; lia)) as Slot.
  split.
  - intros name g b Find Low. destruct (pin _ _ Low) as [-> ->]. reflexivity.
  - split.
    + intros name g tag need' ws res b Find Low Obj. destruct (pin _ _ Low) as [-> ->].
      change (Some (Semantics.Defined f) = Some (Semantics.Defined g)) in Find. injection Find as <-. discriminate.
    + split; [intros name g tag entry b pc v m Find Obj Fast; discriminate|]. split.
      * intros name g need' ws res b Strong Find Low Obj. destruct (pin _ _ Low) as [-> ->].
        exists dst. split; [reflexivity|]. split; [exact Read|]. intros pc Label.
        vm_compute in Label. injection Label as <-. reflexivity.
      * intros name g b caller block tmp r actual tag Find Low. destruct (pin _ _ Low) as [-> ->].
        change (Some (Semantics.Defined f) = Some (Semantics.Defined g)) in Find. injection Find as <-.
        intros. exact Slot.
Qed.
Example refused : ~ loaded 0.
Proof. intro Load. exact (no_body (links 0 Load)). Qed.
Example accepted : dynamic_links (W target) md (addr (raw i)) (env (raw i)).
Proof. exact (links target relocated). Qed.
