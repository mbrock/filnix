(** A global copy can enter a local [[getter]], use a runtime service,
    or enter another file. Only the third route suspends the caller. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64AuditCompiler Amd64Compiled
  Amd64Labels Located Gimso SelectTerms SelectRep SelectDriver SelectGetterForm SelectRouting
  SelectCrossEdge FunctionImage ImageViews SelectGetterRoots SelectGetterRun ImageGetterRow.
From Backend Require ImagePolicy SelectRun LinkedIR SelectFamilies SelectWeak SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** A hidden weak entry can redirect a call despite a local label.
    We check that these directives name no getters in this listing. *)
Definition visible code := forallb (fun l => match l with
  | Dir (DHidden (LSym s)) => negb (String.prefix "pizlonated_" s)
  | _ => true end) code.

Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable L : LinkedIR.links.
Variable i : id.
Variable D : SelectRuntime.footprint.
Let A := files i.
Let w := active_world V i D.
Let md := program A.
Let ge := env A.

Lemma here n p remote u : visible (code A) = true -> image_linked files locate units relocate ->
  label_pc (code A) (getter_symbol (name_text n)) = Some p -> (p < List.length (code A))%nat ->
  ImagePolicy.leaves files locate relocate i (ins0 "call" [get_operand remote n]) u = false.
Proof.
  intros Visible Linked Label Bound. set (s := getter_symbol (name_text n)) in *.
  assert (Public : forall a, ~ weak_entry files i s a).
  { intros a [_ [Hidden _]]. unfold visible in Visible. rewrite forallb_forall in Visible. specialize (Visible _ Hidden).
    unfold s,getter_symbol in Visible. destruct (name_text n); discriminate. }
  destruct (proj1 Linked i s) as [(j & q & (_ & _ & [a Weak] & _) & _)|[[_ Link]|(x & a & key & Weak & _)]];
    [exact (False_rect _ (Public a Weak))| |exact (False_rect _ (Public a Weak))].
  pose proof (@Amd64File.linked _ _ (addr A) s p Label) as Address.
  destruct (Amd64File.covers _ _ (addr A) p Bound) as (dst & Line & _).
  unfold ImagePolicy.leaves,foreign,destination,file_decode,local_call,outside_call. destruct remote; cbn [get_operand helper_form ins0 sym plt]; fold s.
  all: unfold A in Label,Address,Line; rewrite Label,Link,Address,Z.eqb_refl; unfold FunctionImage.lookup; rewrite Line;
    destruct (Fin.eq_dec i i); [reflexivity|contradiction].
Qed.

Theorem getter_row c borrowed : built A -> image_linked files locate units relocate ->
  links_at files locate units relocate V L i -> entry files locate relocate w i c ->
  SelectRuntime.ready w md c -> SelectWeak.weak_links w md ge -> visible (code A) = true ->
  (forall n, copies_global md n -> imported_ok md n = true -> resolution files locate relocate V i D n) ->
  forall os (a : addresses (rt A) (output_lines os)) (mode : routing a),
    force_pieces (Regs.module_code_allocated md) = Some os -> code A = output_lines os ->
    policy_of mode = ImagePolicy.policy files locate units relocate w L i ->
    SelectFamilies.row (OutsideStep:=LinkedIR.E_link L) w md os a ge borrowed mode (fun d => d = c) (fam_get md).
Proof.
  intros (Valid & _ & (pieces & Produced & Listing & Unique) & Env) Linked Links Entry Ready Weak Visible Resolve
    os a mode Built Code Policy x d l pc u -> _ Ok Site Cut Machine Inv.
  rewrite Code in Unique.
  apply (SelectInv.forget_regions mode).
  refine (getter_run_by w md os a ge mode (proj1 Entry) Valid Built Unique Env
    (fun y Y => SelectFamilies.origin_address md os a Built y "c" Y (or_introl eq_refl)) _ c x _ l pc u Ok Site Cut Machine Inv).
  - intros n dst remote t Label Bound. unfold stays. rewrite Policy. rewrite <- Code in Label,Bound.
    exact (here n dst remote t Visible Linked Label Bound).
  - intros n _ Copy. split; [intros; exact Weak|]. intros Test.
    destruct (imported_copy _ _ _ Valid Built Test) as [Kind Label]. split.
    { destruct (Kind Copy) as [Value|Outside].
      - intros b. exact (proj2 (proj2 Weak) n b Value).
      - exact (function_lookup files locate units relocate V L i D c Links Entry n Outside Copy). }
    rewrite Policy.
    rewrite <- Code in Label |- *. intros p v state K ro arrays s line At Bound Leaves Range Align Limit Low Sep Access.
    exact (ImageGetterRow.offer files locate units relocate V L i D c state p v K ro arrays n (Resolve n Copy Test)
      Copy Links Entry Ready Label Leaves Bound (conj Range (conj Align (conj Limit (conj Low (conj Sep Access)))))).
Qed.
End Image.
