(** Both adapters can stop when the runtime runs out of space. We
    check that the image supplies both rows at the same instruction.
    The successful return has a separate control in [TwoSuccess]. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64File
  Amd64ProcedureLoop Gimso SelectTerms SelectRuntime SelectCrossEdge FunctionImage SelectIndirectLink
  OutsideRow SelectDriver SelectRep ImageViews Amd64Compiled Regs OutsideReplay TwoBase.
From Backend Require ImageBuild ImageEnvironment SelectImport Sites Indirect Inventory Provider NextChoice
  DirectManifest ImageRows SelectDynamicForm SelectImportLane SelectRebind Ownership OpenIR Amd64Step.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition abort : Indirect.decoder := fun _ _ _ => False.
Definition decl f := mkFunc (sym f) (TAtom "export") (RClass W)
  (if f then [(W,TAtom "p")] else [(W,TAtom "p");(W,TAtom "p")]) [].
Lemma provider E f D d args : (match d with CTuple _ => False | _ => True end) ->
  OutsideRow.row E files loc i (active_world V i D) abort (sym f) (base f) (decl f)
    (adapter f) (key f) Adapter (tag f) d args.
Proof.
  intro Shape. unfold OutsideRow.row.
  do 10 (split; [first [exact Shape|destruct f; vm_compute; repeat split; discriminate || reflexivity]|]).
  split.
  - constructor. unfold OutsideRow.packet. cbv zeta. intros.
    destruct f; exists Exhausted; split; [reflexivity|left; exact I|reflexivity|left; exact I].
  - destruct f.
    + change (fast_object (active_world V i D) (sym true)) with (Some (135,9487424)).
      do 5 (split; [reflexivity || discriminate|]). intros u m Rep. exact (proj1 Rep).
    + change (fast_object (active_world V i D) (sym false)) with (@None (Z*Z)).
      split; [reflexivity|]. split.
      * split; [vm_compute; easy|]. intros u m Rep.
        destruct (proj2 Rep) as (_ & _ & A & B & C & H). exact (conj C (conj H (conj A B))).
      * intros u m Rep. destruct (proj2 Rep) as (A & B & _). exact (conj A B).
Qed.
Lemma single (j:Fin.t 1) : j = i.
Proof. pose proof (Ownership.full 1 j) as H. change (In j [i]) in H. cbn in H. intuition. Qed.
Lemma required : Indirect.requires raw loc V [] (fun _ => false) abort test.
Proof.
  intros _. exists T. split.
  - intros j k q D d child F thread w Honest _ _. unfold w in Honest. rewrite (single j) in Honest. rewrite (single k).
    change (honest (rebind (active_world V i D) d) (rt (files i))).
    apply SelectRebind.honest_rebind; [|exact Honest]. constructor; intros; match goal with
    | H : valid_call _ _ _ |- _ => destruct H as [_ Bad]; contradiction end.
  - split; [exact (Indirect.build T 0 (src miss) (ls miss) points 1 built choose helpers V [] i)|].
    split; [reflexivity|]. split.
    { split.
      - intros j os x Check b fast generic tag (k & n & f & l & q & Low & No & _). discriminate.
      - intros j os x Check A ord eb off op idx out p sig args size cells need results n b g Act Dec Low No. discriminate. }
    intros j os x. rewrite (single j). unfold test. rewrite andb_true_iff. intros [Full Guard].
    split; [exact Full|]. split.
    2: { eapply Indirect.clear_empty with (T:=T); [intros b H; exact H|reflexivity]. }
    unfold Indirect.outside. destruct (action x) as [| |a b c op| |]; try discriminate.
    destruct (SelectDynamicForm.decode op) as [((((((((idx,out),p),sig),args),size),cells),need),results)|]; [|discriminate].
    apply andb_true_iff in Guard as [Tag Shape]. apply Z.eqb_eq in Tag. subst sig.
    intros n addr (r & Find & Name & Value & _).
    apply ImageRows.named_spec in Find as (_ & InRow & _).
    change (In r [entry true;entry false]) in InRow.
    destruct InRow as [<-|[<-|[]]]; subst n; injection Value as <-.
    + exists (decl true),Adapter,(adapter true),(key true). split; [reflexivity|]. split; [reflexivity|].
      intros D. apply provider. destruct (SelectImportLane.binding_of _ _); auto; discriminate.
    + exists (decl false),Adapter,(adapter false),(key false). split; [reflexivity|]. split; [reflexivity|].
      intros D. apply provider. destruct (SelectImportLane.binding_of _ _); auto; discriminate.
Qed.
