(** This example replaces the null test with a function that returns
    its own address. The linker now supplies a fast entry as well as
    the header that the argument example used. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64ProcedureLoop
  Amd64AuditDecode Amd64File Amd64Compiled Amd64AuditCompiler Amd64AuditInterface Amd64AuditWorld
  Gimso SelectDriver SelectFamilies SelectRuntime Amd64NativeHeap Amd64Machine Amd64Word Amd64Memory
  Amd64Procedure SelectRep SelectFootprint SelectFunctionArgument SelectGetterForm SelectCall SelectTerms.
From Backend Require SelectGetterExample SelectFunctionGet.
Import ListNotations Argument.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Module Body.
Import IRNotation.
Definition self := ir_fn{ "export" "is_null"() -> (RClass P) {
  @"start": %"p":P = Copy $"is_null" => ret %"p" } }.
Definition missing := ir_fn{ "export" "address"() -> (RClass P) {
  @"start": %"p":P = Copy $"is_null" => ret %"p" } }.
End Body.
Import Body.
Definition model := model_for true.
Definition s := state_for true.
Definition md := [IFunc self].
Definition code := Eval vm_compute in match force_pieces (module_code_allocated md) with
  | Some out => output_lines out | None => [] end.
Definition interface_of_self : interface.
Proof.
  let value := eval vm_compute in (function_interface (module_symbols md) self) in
  lazymatch value with Some ?x => exact x end.
Defined.
Definition request := mkFunctionCall (symbol interface_of_self) self [] ArenaEntry.m s.
Definition env := mkGenv md [(target,mkPtr 4096 (Fn target))] (fun _ _ => None).

Example missing_definition : let file := [IFunc missing] in
  SelectFunctionGet.function_ok file target = false /\ existsb (fam_function_get file) (items file) = false.
Proof. vm_compute. easy. Qed.

Lemma copied n : copies_global md n -> n = target.
Proof.
  intros (f & b & d & [E|[]] & B & I). injection E as <-.
  destruct B as [<-|[]]. destruct I as [Eq|[]]. now injection Eq as <- <-.
Qed.

(** The getter returns to line 23 without entering the generic adapter.
    Only that adapter could call a runtime helper in this file. *)
Section Path.
Context {rt} (a : addresses rt code).
Definition inside pc := (pc <= 50)%nat.
Local Abbreviation path := (SelectGetterExample.follows a inside 33 50 0).
Lemma instruction n pc v op suf args : inside pc -> Nat.eqb pc 33 = false -> Nat.eqb pc 50 = false ->
  nth_error code pc = Some (Ins op suf args) ->
  (forall h, match file_step a h pc (Ins op suf args) v with
    | Some (Go j,t) => path n j t | Some (Halt (Escaped _),_) => False | _ => True end) -> path (S n) pc v.
Proof. intros I N R At Step. split; [exact I|]. now rewrite N,R,At. Qed.

Local Ltac advance :=
  eapply instruction; [unfold inside; lia|reflexivity|reflexivity|reflexivity|intro];
  match goal with |- context [file_step _ _ _ _ ?v] => let u := fresh "u" in set (u := v) end.
Local Ltac origin_step Origin :=
  cbn [file_step local_call helper_form extra_decode is_ret procedure_step];
  match goal with |- context [flow_step ?r _ (Ins _ _ [_; OReg ?dst]) ?u] =>
    change (flow_step r _ _ u) with (symbolic_address r ".Lis_null..origin_c" dst u) end;
  unfold symbolic_address; rewrite Origin.

Lemma skip_label n v : path n 20 v -> path (S n) 19 v.
Proof. intro Rest. split; [unfold inside; lia|exact Rest]. Qed.

Lemma resume n v : word_at v (stack v) = address_of a 23 ->
  path n 23 (set_reg S64 RSP (stack v + 8) v) -> path (S n) 50 v.
Proof.
  intros Word Rest. split; [unfold inside; lia|]. split; [|exact Rest].
  rewrite Word. eapply (Amd64File.returns_to _ _ a 22); [reflexivity|vm_compute; lia].
Qed.

Lemma after_call n v : honest model rt -> word_at v (stack v) = address_of a 23 ->
  path n 23 (set_reg S64 RSP (stack v + 8) (set_reg S64 RDX 4096 (set_reg S64 RAX 4096 v))) ->
  path (S (S (S n))) 48 v.
Proof.
  intros H Return Rest.
  assert (Symbol : symbol_address rt "pizlonatedFO_is_null" = Some 4080)
    by exact (proj1 (linked_functions _ _ H target 4096 eq_refl)).
  assert (Lea : forall h v, file_step a h 48 (ins "lea" "q" [ORip (EmitObject.payload_of "pizlonatedFO_is_null");reg "rax"]) v =
    Some (Go 49,set_reg S64 RAX 4096 v)).
  { intros noise t. change (option_map (fun header => (Go 49,set_reg S64 RAX (header+16) t))
      (symbol_address rt "pizlonatedFO_is_null") = Some (Go 49,set_reg S64 RAX 4096 t)). now rewrite Symbol. }
  advance. rewrite Lea. advance. apply resume; [exact Return|exact Rest].
Qed.

Lemma start_path : honest model rt -> path 32 5 s.
Proof.
  intro H. pose proof (linked _ _ a ".Lis_null..origin_c" 101 eq_refl) as Origin.
  do 11 advance. origin_step Origin. do 3 advance.
  apply skip_label. do 2 advance. origin_step Origin. advance.
  apply after_call; [exact H|exact (saved_address a u15 23 ltac:(vm_compute; lia))|].
  vm_compute. repeat constructor.
Qed.
End Path.

Lemma ready_self : SelectRuntime.ready_all model md request.
Proof.
  pose proof (proj1 (ready_image true)) as Old. split; [constructor; try solve [intro Bad; exfalso; now apply Bad]|].
  - apply ready_admitted. split; [|split; [constructor|]].
    2: { intros x i [E|[]] Found. injection E as <-.
         change (Some interface_of_self = Some i) in Found. injection Found as <-. vm_compute. easy. }
    split; [now left|].
    exists interface_of_self, (Amd64AuditWorld.World s ArenaEntry.m (fun _ => false) (fun _ => CNone)).
    split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [|split; [reflexivity|split; [intros i Bad; contradiction|exact I]]].
    split.
    + constructor; [vm_compute; easy|reflexivity|vm_compute; easy|vm_compute; easy|left; vm_compute; easy|intros r Bad; contradiction].
    + split; [|split; [vm_compute; easy|split; [vm_compute; easy|split; [left; vm_compute; easy|reflexivity]]]].
      exists (plain (fun _ => False)). split; [intros t _ _; constructor; intros; contradiction|].
      split; [intros; contradiction|]. split; [apply no_frames; [reflexivity|intros b r Bad; contradiction]|].
      split; [intros n; exact I|].
      split; [intros n g flag; discriminate|]. split; [|split; [split; [intros lw b flag|intros lw n]; intros (d & r & a & Bad & _); contradiction|split; [intros x Meta b r Bad; contradiction|apply empty_registration]]].
      split; [|exact (proj2 (initial_origins _ _ _ Old))].
      intros x [E|[]] which Kind. injection E as Eq. subst x.
      destruct Kind as [<-|[<-|[]]]; eexists; eexists; split;
        [left; reflexivity| |right; left; reflexivity|];
        intros pl Lower; vm_compute in Lower; injection Lower as Eq; subst pl; repeat split.
  - exact (initial_history _ _ _ Old).
  - exact (function_space _ _ _ Old).
  - exact (initial_bytes _ _ _ Old).
  - exact (initial_regions _ _ _ Old).
  - reflexivity.
  - split; [intros n lk a items link flags [Bad|[]]; discriminate|intros; discriminate].
  - intros n [Copy _]. rewrite (copied _ Copy). now exists 4096.
  - intros n g sig ([Copy _] & Find & need & ws & res & Obj).
    rewrite (copied _ Copy) in Find |- *. change (Some (Semantics.Defined self) = Some (Semantics.Defined g)) in Find.
    injection Find as <-. vm_compute in Obj. injection Obj as <- _ _ _. now exists 8192.
  - intros n ((g & b & d & args & [E|[]] & B & I) & _). injection E as <-.
    destruct B as [<-|[]]. destruct I as [Bad|[]]. discriminate.
  - intros n ((g & b & d & [E|[]] & B & I) & Get & _). injection E as <-.
    destruct B as [<-|[]]. destruct I as [Eq|[]]. injection Eq as <- <-. discriminate.
  - exact (private_stable _ _ _ Old).
  - exact (payload_stable _ _ _ Old).
  - exact (pointer_stable _ _ _ Old).
  - apply flat_locals; [reflexivity|]. intros g [E|[]]. injection E as <-. reflexivity.
  - apply sample_inline; reflexivity.
  - apply empty_confined.
  - intros rt listing a pc l name v mem H (outputs & Build & Eq & _) Outside Reach Here Actual _ _ _.
    assert (Code : listing = code).
    { rewrite Eq. change (output_lines outputs = match force_pieces (module_code_allocated md) with
        | Some out => output_lines out | None => [] end). now rewrite Build. }
    clear Eq. subst listing.
    pose proof (SelectGetterExample.getter_only a inside 33 50 request 32 pc v eq_refl eq_refl eq_refl
      (start_path a H) Outside Reach) as Bound.
    unfold inside in Bound. do 51 (destruct pc as [|pc]; [injection Here as E; subst l;
      destruct Actual as [[Local Form]|[arg [Decode _]]]; try discriminate|]). all: try lia.
Qed.

Example linked_self : validated md /\ covered family md /\ compiles_to_amd64 md code /\
  honest model runtime /\ SelectRuntime.ready_all model md request /\ environment_of md runtime env /\
  local_value md target /\ function_check_res env (mkPtr 4096 (Fn target)) = Some ok.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - split; [intros g [E|[]]; injection E as <-; reflexivity|]. split; [|vm_compute; reflexivity].
    intros g p r bs b i [E|[]]. injection E as <-. intros _ _ _ [<-|[]] [<-|[]]. exact I.
  - split; [eexists; vm_compute; easy|]. split; [exact (linked_image true)|]. split; [exact ready_self|]. split.
    + constructor.
      * split; [reflexivity|]. split; [|intros; discriminate]. intros n p [E|[]]. injection E as <- <-. vm_compute. easy.
      * intros n lk align items link flags header [Bad|[]]. discriminate.
      * intros n h [Copy _]. rewrite (copied _ Copy). intro Eq. change (Some 4080 = Some h) in Eq. now injection Eq as <-.
      * intros n b flag [Copy [Getter _]]. rewrite (copied _ Copy) in Getter. discriminate.
    + split; [|reflexivity]. split; [|split; [reflexivity|now exists self]].
      exists self. eexists. exists (TAtom "p"). split; [now left|]. split; [left; reflexivity|now left].
Qed.
